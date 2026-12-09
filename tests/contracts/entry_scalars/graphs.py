"""Symbolic scalar entry values (M2b): graphs judged by the native kernel and Lean.

A record provider may declare size_t members whose entry values are fresh symbols
(`entry_scalar MEMBER SYMBOL`) and relations between those entry values
(`entry_relation le A B`, `entry_relation le_if_positive X A B`). The relations are
trusted entry premises about the symbols: no store changes a symbol, so no relation
goes stale; a store rebinds the member instead. A value load (`load_value`) claims the
symbol the member holds and both engines check the claim against the member's cell.
Each graph is judged by both engines, which must agree with each other and with the
expected verdict; for borrowed receivers that are not refused, their return states
(`borrow-exits`) are compared too. Not production evidence.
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

# LimitBuf on LP64 (include/limited.h): alloc 0, data 1, len 2, cap 3, max_size 4, small 5 (uint),
# signed_len 6 (long).
RECORD = ("typed_record 0 72 8 64 desc:64:16:8 own:64:24:8 ulong:64:32:8 ulong:64:40:8 ulong:64:48:8 "
          "uint:32:56:4 long:64:64:8")
OFFSET = {2: 256, 3: 320, 4: 384}
SYMBOL = {2: 4, 3: 5, 4: 6}          # entry symbol slot of each declared member
SCALARS = ((2, 4), (3, 5), (4, 6))
RELATIONS = ("le 2 3", "le_if_positive 4 2 4")


def header(mode="shared", scalars=SCALARS, relations=RELATIONS, child="3 3 nullable", extra_slots=(), shape=None):
    rows = ["crust-ir 1", "scalar_function void 32", RECORD,
            f"{shape or ('aggregate_borrow' if mode else 'aggregate_drop')} 1 0 3", "owned_field 3 0 1",
            "entry_record 1 0 2 8", "entry_descriptor 0 0", f"entry_child {child}"]
    rows += [f"receiver {mode}"] if mode else []
    rows += [f"entry_scalar {m} {k}" for m, k in scalars]
    rows += [f"entry_relation {r}" for r in relations]
    rows += ["allocator_instance 0", "size_bits 64", "extent_literal 2 72", "slot 0 allocator", "slot 1 owner",
             "slot 2 symbol", "slot 3 owner", "slot 4 symbol", "slot 5 symbol", "slot 6 symbol",
             "slot 7 extent", "slot 8 extent", "slot 9 loan", "slot 10 loan", "slot 11 symbol", *extra_slots]
    return "\n".join(rows) + "\n"


def block(n, lines, term="return"):
    return f"block {n}\n" + "".join(f"  {line}\n" for line in list(lines) + [term])


def load(member, local=7, loan=9, claim=None, at=20):
    claim = SYMBOL.get(member, 4) if claim is None else claim
    return [f"shared 1 {loan} @{at}", f"load_value {loan} 0 {member} {OFFSET.get(member, 256)} {local} {claim} @{at}",
            f"end {loan} @{at}"]


def store_value(member, local=7, at=21):
    return [f"store_value 1 0 {member} {OFFSET.get(member, 256)} {local} @{at}"]


STORE_LEN_ZERO = ["define_int 0 @22", "store_member 1 0 2 ulong 64 256 0 0 @22"]
CHILD_RELEASE = ["shared 1 9 @23", "load_descriptor 9 0 0 128 0 @23", "end 9 @23", "define_int 0 @23",
                 "release_sized 3 0 member 0 3 ulong 64 320 BLOCK K @23"]


def body(*blocks, **kw):
    return header(**kw) + "".join(blocks)


def with_block(n, lines, term="return"):
    out = []
    for line in lines:
        out.append(line.replace("BLOCK K", f"{n} {len(out) - 1}") if "BLOCK K" in line else line)
    return block(n, out, term)


cases = {
    # Valid symbolic entry values.
    "shared: scalars declared, nothing read": (body(block(0, [])), "accepted"),
    "shared: every entry value read": (body(block(0, load(2) + load(3, 8, 10) + load(4, 7, 9))), "accepted"),
    "exclusive: cap's value stored into max_size": (body(block(0, load(3) + store_value(4)), mode="exclusive"),
                                                    "accepted"),
    "exclusive: len rebound by a literal store": (body(block(0, STORE_LEN_ZERO), mode="exclusive"), "accepted"),
    "consumed record with entry scalars": (
        header(mode=None) + block(0, [], "present 3 @19 1 2") + with_block(1, CHILD_RELEASE, "edges 2") +
        block(2, ["shared 1 10 @24", "load_descriptor 10 0 0 128 0 @24", "end 10 @24", "define_int 72 @24",
                  "define_int 0 @24", "release_sized 1 0 2 3 2 4 @24"]), "accepted"),
    # Missing scalar initialization: only declared members hold entry values.
    "load of an undeclared member": (body(block(0, load(4, claim=6)), scalars=SCALARS[:2], relations=("le 2 3",)),
                                     "CR008"),
    "value load without entry scalars": (body(block(0, load(2)), scalars=(), relations=()), "unsupported"),
    "value store without entry scalars": (body(block(0, load(2) + store_value(4)), mode="exclusive", scalars=(),
                                               relations=()), "unsupported"),
    # Incorrect scalar types or ranges.
    "entry scalar on a 32-bit member": (body(block(0, []), scalars=((5, 4),), relations=()), "unsupported"),
    "entry scalar on a signed member": (body(block(0, []), scalars=((6, 4),), relations=()), "unsupported"),
    "entry scalar on the descriptor member": (body(block(0, []), scalars=((0, 4),), relations=()), "unsupported"),
    "entry scalar on the owned member": (body(block(0, []), scalars=((1, 4),), relations=()), "unsupported"),
    # Inconsistent declared relations.
    "relation naming an undeclared member": (body(block(0, []), relations=("le 2 5",)), "unsupported"),
    "relation of a member with itself": (body(block(0, []), relations=("le 2 2",)), "unsupported"),
    "repeated relation": (body(block(0, []), relations=("le 2 3", "le 2 3")), "unsupported"),
    "conditional relation on an undeclared member": (body(block(0, []), relations=("le_if_positive 6 2 4",)),
                                                     "unsupported"),
    # Distinct symbols are never equal.
    "two members sharing one symbol": (body(block(0, []), scalars=((2, 4), (3, 4)), relations=()), "unsupported"),
    "a load claiming another member's symbol": (body(block(0, load(2, claim=5))), "CR008"),
    "a load claiming an unrelated symbol": (body(block(0, load(2, claim=11))), "CR008"),
    # cap and the captured child extent.
    "cap's entry symbol is the record key": (body(block(0, []), scalars=((2, 4), (3, 2), (4, 6))), "unsupported"),
    "extent relation through len, release through cap": (
        body(block(0, [], "present 3 @19 1 2"), with_block(1, CHILD_RELEASE + ["set_null 3 @24"], "edges 2"), block(2, []),
             mode="exclusive", child="3 2 nullable"), "CR008"),
    # Writes that end what the entry established; no relation carried across a write.
    "a load of len after len was rebound": (body(block(0, STORE_LEN_ZERO + load(2)), mode="exclusive"), "CR008"),
    "a load of len after len took max_size's value": (
        body(block(0, load(4, 8, 10) + store_value(2, 8) + load(2)), mode="exclusive"), "CR008"),
    "cap rebound while the child is live": (body(block(0, load(2) + store_value(3)), mode="exclusive"), "CR008"),
    # Shared-receiver mutation and unauthorized resource operations.
    "shared: value store": (body(block(0, load(3) + store_value(4))), "unsupported"),
    "shared: literal store": (body(block(0, STORE_LEN_ZERO)), "unsupported"),
    "exclusive: record release": (
        body(block(0, ["shared 1 10 @24", "load_descriptor 10 0 0 128 0 @24", "end 10 @24", "define_int 72 @24",
                       "define_int 0 @24", "release_sized 1 0 0 3 0 4 @24"]), mode="exclusive", child="3 3 live"),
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


def normalise(lines):
    out = []
    for line in lines:
        row = strip(json.loads(line))
        if isinstance(row.get("state"), dict):  # an allocator slot without an instance: `n` natively, `-` in Lean
            row["state"]["slots"] = ["-" if i == 0 and b == "n" else b for i, b in enumerate(row["state"]["slots"])]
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
        return subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", command, path], cwd=work, env=env,
                              capture_output=True, text=True, timeout=120).stdout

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
                                               text=True, timeout=30).stdout.splitlines())
            l_exits = normalise(lean("borrow-exits", text).splitlines())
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
        raise SystemExit(f"{len(failed)} entry-scalar graph checks failed: " + ", ".join(failed))
    print(f"{len(cases)} entry-scalar graphs judged identically by the kernel and Lean; return states compared "
          f"for {compared}")
