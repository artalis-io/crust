"""Provider signature graphs (M2a): further formals and int literal results.

A record provider (consumed or borrowed) may declare further formals after its
receiver (`provider_input ORDINAL size|byte_source`), which bind nothing, and an
int result (`scalar_function int 32`), which is an integer literal at every
return. The receiver invariant (borrowed) or the discharge of every resource
(consumed) is checked at every return, independently of the returned value.
Each graph is judged by the native kernel and by independent Lean replay, which
must agree with each other and with the expected verdict; for borrowed receivers
that are not refused, their return states (`borrow-exits`) are compared too.
Not production evidence.
"""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, help="compiled model directory (LEAN_PATH); built if omitted")
cli.add_argument("--only", help="run the cases whose name contains this text")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]

# PoolBuf on LP64 (tests/contracts/consumed_records/include/containers.h): members alloc 0,
# data 1, len 2, cap 3.
RECORD = "typed_record 0 48 8 64 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8"
CAP = "member 0 3 ulong 64 320"


def header(result="int", mode="shared", inputs=(("1", "byte_source"), ("2", "size")), shape=None, entry_child="nullable",
           extra_inputs=()):
    shape = shape or ("aggregate_borrow" if mode else "aggregate_drop")
    rows = ["crust-ir 1", f"scalar_function {result} 32", RECORD, f"{shape} 1 0 3", "owned_field 3 0 1",
            "entry_record 1 0 2 8", "entry_descriptor 0 0", f"entry_child 3 3 {entry_child}"]
    rows += [f"receiver {mode}"] if mode else []
    rows += [f"provider_input {o} {k}" for o, k in list(inputs) + list(extra_inputs)]
    rows += ["allocator_instance 0", "size_bits 64", "extent_literal 2 48", "slot 0 allocator", "slot 1 owner",
             "slot 2 symbol", "slot 3 owner", "slot 4 loan", "slot 5 loan"]
    return "\n".join(rows) + "\n"


def block(n, lines, term):
    out = []
    for line in lines:
        if "BLOCK K BLOCK K1" in line:
            k = len(out) - 2
            line = line.replace("BLOCK K BLOCK K1", f"{n} {k} {n} {k+1}")
        elif "BLOCK K" in line:
            line = line.replace("BLOCK K", f"{n} {len(out) - 1}")
        out.append(line)
    return f"block {n}\n" + "".join(f"  {line}\n" for line in out + [term])


def load(loan, at=20):
    return [f"shared 1 {loan} @{at}", f"load_descriptor {loan} 0 0 128 0 @{at}", f"end {loan} @{at}"]


CHILD_RELEASE = load(4) + ["define_int 0 @21", f"release_sized 3 0 {CAP} BLOCK K @21"]
RECORD_RELEASE = load(5, 22) + ["define_int 48 @22", "define_int 0 @22", "release_sized 1 0 BLOCK K BLOCK K1 @22"]


def guarded(then, then_term, other, other_term, **kw):
    return header(**kw) + block(0, [], "present 3 @19 1 2") + block(1, then, then_term) + block(2, other, other_term)


cases = {
    # Positive: further formals and literal results.
    "shared: formals declared, return 0": (header() + block(0, [], "return_int 0"), "accepted"),
    "shared: one size formal, void result": (header(result="void", inputs=(("1", "size"),)) + block(0, [], "return"),
                                             "accepted"),
    "shared: two returns with different results": (guarded([], "return_int 1", [], "return_int 0"), "accepted"),
    "shared: negative result": (header() + block(0, [], "return_int -1"), "accepted"),
    "exclusive: child released and nulled, result 1; else 0": (
        guarded(CHILD_RELEASE + ["set_null 3 @22"], "return_int 1", [], "return_int 0", mode="exclusive"), "accepted"),
    "consumed: child and record released, result 0": (
        guarded(CHILD_RELEASE, "edges 3", [], "edges 3", mode=None) + block(3, RECORD_RELEASE, "return_int 0"),
        "accepted"),
    "existing one-formal void borrowed provider": (header(result="void", inputs=()) + block(0, [], "return"),
                                                   "accepted"),
    # The receiver invariant at every return, whatever the result.
    "exclusive: result 1 with the child released, member not nulled": (
        guarded(CHILD_RELEASE, "return_int 1", [], "return_int 0", mode="exclusive"), "CR007"),
    "consumed: record not released, result 0": (
        guarded(CHILD_RELEASE, "edges 3", [], "edges 3", mode=None) + block(3, [], "return_int 0"), "CR004"),
    # Results: literal only, of int range, at every return.
    "a reachable return without a result": (guarded([], "return_int 1", [], "return"), "CR008"),
    "a result other than a literal": (header() + block(0, ["define_int 0 @9"], "return_value 0 0"), "unsupported"),
    "a result outside int": (header() + block(0, [], "return_int 2147483648"), "unsupported"),
    "a void provider returning a value": (header(result="void") + block(0, [], "return_int 0"), "unsupported"),
    # Declared formals: in signature order, of a known kind, only on a record provider.
    "formals out of order": (header(inputs=(("2", "size"), ("1", "byte_source"))) + block(0, [], "return_int 0"),
                             "unsupported"),
    "an unknown formal kind": (header(inputs=(("1", "readable_bytes"),)) + block(0, [], "return_int 0"), "unsupported"),
    "a formal outside a record provider": (
        "crust-ir 1\nscalar_function int 32\nprovider_input 1 size\nblock 0\n  return_int 0\n", "unsupported"),
    # Authority is unchanged by the signature.
    "shared: member store with a result": (
        header() + block(0, ["define_int 0 @18", "store_member 1 0 2 ulong 64 256 0 0 @18"], "return_int 0"),
        "unsupported"),
    "exclusive: record released with a result": (
        guarded(CHILD_RELEASE, "edges 3", [], "edges 3", mode="exclusive") + block(3, RECORD_RELEASE, "return_int 0"),
        "unsupported"),
}


def kernel(text):
    run = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=30)
    if run.returncode == 0:
        return "accepted"
    code = (run.stderr.split() or ["error"])[0]
    return "unsupported" if code in ("CR900", "CR902") else code


def strip(value):
    if isinstance(value, dict):
        return {k: strip(v) for k, v in value.items() if k != "native"}
    if isinstance(value, list):
        return [strip(v) for v in value]
    return value


def normalise(lines, allocators):
    out = []
    for line in lines:
        row = strip(json.loads(line))
        if isinstance(row.get("state"), dict):
            row["state"]["slots"] = ["-" if i in allocators and b == "n" else b
                                     for i, b in enumerate(row["state"]["slots"])]
        out.append(json.dumps(row, sort_keys=True))
    return out


with tempfile.TemporaryDirectory() as work:
    if opts.modules:
        modules = opts.modules
    else:
        import sys
        sys.path.insert(0, str(root / "src/contracts"))
        from lean_model import model_directory
        modules = model_directory(opts.lean, ("ResourceCFG",), scratch=work, formal=root / "formal/lean").path
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(modules)}
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")

    def lean(command, text):
        path = Path(work) / "graph.ir"
        path.write_text(text)
        run = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", command, path], cwd=work, env=env,
                             capture_output=True, text=True, timeout=120)
        return run.stdout

    failed, compared = [], 0
    for name, (text, expected) in cases.items():
        if opts.only and opts.only not in name:
            continue
        native, replay = kernel(text), lean("invocation", text).strip()
        want = {"accepted": "accepted", "unsupported": "unsupported"}.get(expected, "rejected")
        ok = native == expected and replay == want
        detail = ""
        if ok and expected != "unsupported" and "receiver " in text:
            n_exits = normalise(subprocess.run([opts.kernel, "--borrow-exits"], input=text, capture_output=True,
                                               text=True, timeout=30).stdout.splitlines(), {0})
            l_exits = normalise(lean("borrow-exits", text).splitlines(), {0})
            n_states = set(n_exits[:-1])
            l_states = {x for x in l_exits[:-1] if x != '{"state": "unreached"}'}
            same = n_exits[-1:] == l_exits[-1:] and n_states <= l_states and (
                expected != "accepted" or (n_states == l_states and all('"holds": true' in x for x in l_states)))
            ok, compared = same, compared + 1
            detail = f"; return states {len(n_states)} native, {len(l_states)} Lean" + ("" if same else " DIFFER")
        print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel {native}, Lean {replay}{detail}")
        if not ok:
            failed.append(name)
    if failed:
        raise SystemExit(f"{len(failed)} provider-signature graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} provider-signature graphs judged identically by the kernel and Lean; "
          f"return states compared for {compared}")
