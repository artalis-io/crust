"""Checked size_t arithmetic and comparisons in record providers (M2c, source level).

A record provider with entry scalars or a `size` formal may compare size_t values
(each outcome adds its path fact) and compute `+` and `-`, each checked: its
mathematical result must be established within [0, SIZE_MAX] on that path, or the
provider is rejected (CR008). Synthetic fixtures over a bounded-buffer container
(include/limited.h) and the D3a `pool` interface; nothing here is production evidence.
For each case:

  * both routes (Python/Lean reference and native) with the same status and refusal;
    for a verified case, identical graphs, premises, guarantees and correspondence
    records, Lean replay accepted;
  * a concrete run of every fixture over boundary inputs (len 0, 1, 26, 27, 59,
    SIZE_MAX - 1, SIZE_MAX; max_size 0 and 64; cap 32, and 2^63 with a null child) under AddressSanitizer and
    -fsanitize=unsigned-integer-overflow: a verified fixture never wraps; for each
    CR008 refusal, whether some input does wrap (a refusal without one is the
    procedure's conservatism, reported as such);
  * contract-form refusals;
  * contract and graph corruptions that both engines accept, refused by both
    correspondence checkers with identical traces.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "kernel", "driver", "crust", "lean", "modules", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
shared = root / "tests/contracts/typed_instances"
INCLUDES = [root / "tests/contracts/entry_scalars/include", root / "tests/contracts/consumed_records/include", shared / "include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
RELATIONS = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
ENTRY = dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
             nullable=True, extent="cap", scalars=["len", "cap", "max_size"], relations=RELATIONS)
INPUTS = [{"parameter": 1, "kind": "byte_source"}, {"parameter": 2, "kind": "size"}]

def row(name, permission="shared", entry=ENTRY, result="void"):
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}],
            "effects": [{"consume": 0}] if permission == "owned" else [], "result": {result: True}, "entry": entry}


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}




def row(name, permission="exclusive", entry=ENTRY, inputs=INPUTS):
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}], "effects": [],
            "result": {"scalar": True}, "entry": entry, "inputs": inputs}


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}


WRAP = "unsigned addition not established without wrap"
UNDER = "unsigned subtraction not established without wrap"
MUL = "unsigned multiplication not established without wrap"
# label: (fixture, contract row, expected status, reason fragment)
CASES = {
    # Formal arithmetic at the SIZE_MAX and zero boundaries.
    "n + 1 after n < SIZE_MAX": ("pa_guard_add", row("pa_guard_add"), "verified", None),
    "n + 1 unguarded": ("pa_add_unguarded", row("pa_add_unguarded"), "rejected", WRAP),
    "n - 1 after n > 0": ("pa_guard_sub", row("pa_guard_sub"), "verified", None),
    "n - 1 unguarded": ("pa_sub_unguarded", row("pa_sub_unguarded"), "rejected", UNDER),
    # Entry relations: unconditional; conditional, active only where its condition is established.
    "cap - len (len <= cap)": ("pa_room", row("pa_room"), "verified", None),
    "shared: cap - len": ("pa_room", row("pa_room", "shared"), "verified", None),
    "cap - len without the relation": ("pa_room", row("pa_room", entry=dict(ENTRY, relations=[RELATIONS[1]])),
                                       "rejected", UNDER),
    "max_size - len without max_size > 0": ("pa_limit_unguarded", row("pa_limit_unguarded"), "rejected", UNDER),
    # Short-circuit evaluation.
    "max_size > 0 && len > max_size - len (bounded append prefix)": (
        "pa_append_bounded", row("pa_append_bounded"), "verified", None),
    "the guard after the difference it protects": ("pa_limit_reversed", row("pa_limit_reversed"), "rejected", UNDER),
    # Branch-local facts and paths.
    "a fact not carried past the join": ("pa_join", row("pa_join"), "rejected", WRAP),
    "one unsafe path among safe ones": ("pa_one_unsafe", row("pa_one_unsafe"), "rejected", WRAP),
    "the unlimited mode (max_size == 0): len + n": ("pa_append", row("pa_append"), "rejected", WRAP),
    # Writes.
    "len rewritten, then read (no stale relation)": ("pa_stale", row("pa_stale"), "rejected", "CR008"),
    "a checked sum stored into len": ("pa_store_sum", row("pa_store_sum"), "verified", None),
    "shared: a checked sum stored": ("pa_store_sum", row("pa_store_sum", "shared"), "unsupported",
                                     "operation outside a shared receiver's permission"),
    # buf_on_data's arithmetic, transcribed (not production evidence): a mutable scalar local, then
    # division and multiplication.
    # Since M2d the reassigned local, the division and the doubling are admitted; without the length
    # guard (e987b54d) the unlimited-mode addition is refused first, as before.
    "buf_on_data lines 11-25 transcribed (e987b54d)": ("pa_keel_prefix", row("pa_keel_prefix"), "rejected", WRAP),
    # size_t compatibility by canonical type identity (the correspondence correction): the configured
    # canonical type of size_t, not its spelling.
    "Keel cab77b02 lines 15-23: SIZE_MAX - br->len (unsigned long, size_t's canonical type)": (
        "pa_keel_hardened", row("pa_keel_hardened"), "verified", None),
    "the hardened guard off by one": ("pa_keel_hardened_off_by_one", row("pa_keel_hardened_off_by_one"),
                                      "rejected", WRAP),
    "a comparison whose first token is a macro expansion": ("pa_macro_first", row("pa_macro_first"), "verified",
                                                            None),
    "a named result declared through a typedef of size_t": ("pa_typedef_chain", row("pa_typedef_chain"),
                                                            "verified", None),
    "unsigned long long: size_t's width, a distinct type": ("pa_wide_type", row("pa_wide_type"), "unsupported",
                                                           "unsupported scalar condition operands"),
    "a member load spelled through a macro (site still refused)": ("pa_macro_load", row("pa_macro_load"),
                                                                   "unsupported", "unsupported macro evaluation site"),
    "another target configuration (LLP64: size_t is unsigned long long)": (
        "pa_keel_hardened", row("pa_keel_hardened"), "unsupported",
        "only the pinned driver's native target is admitted"),
    # M2d: reassigned locals, definite initialization, division and multiplication by constants.
    "buf_on_data cab77b02 lines 15-32 (guard, limits, capacity growth), transcribed": (
        "sa_growth", row("sa_growth"), "verified", None),
    "the same growth without the length guard (e987b54d)": ("sa_growth_unguarded", row("sa_growth_unguarded"),
                                                            "rejected", WRAP),
    "cap * 2 without a bound": ("sa_double_unguarded", row("sa_double_unguarded"), "rejected", MUL),
    "cap * 2 under cap <= SIZE_MAX / 2 + 1": ("sa_double_off_by_one", row("sa_double_off_by_one"), "rejected", MUL),
    "2 * (len / 2) <= len (the exact quotient)": ("sa_halves", row("sa_halves"), "verified", None),
    "2 * (len / 2) - len (odd len)": ("sa_halves_rounded", row("sa_halves_rounded"), "rejected", UNDER),
    "a local read before any assignment": ("sa_uninitialized", row("sa_uninitialized"), "rejected", "CR001"),
    "assigned on one branch, read on both": ("sa_branch_initialized", row("sa_branch_initialized"), "rejected",
                                             "CR001"),
    "a reassigned local's earlier bound": ("sa_stale", row("sa_stale"), "rejected", MUL),
    "a constant assigned, then scaled": ("sa_constant", row("sa_constant"), "verified", None),
    "a product of two values": ("sa_product", row("sa_product"), "unsupported", "unsupported size_t local initializer"),
    "a factor read at run time": ("sa_narrow_factor", row("sa_narrow_factor"), "unsupported",
                                  "unsupported size_t local initializer"),
    # Outside M2c.
    "multiplication by a constant under a bound (admitted since M2d)": ("pa_multiply", row("pa_multiply"),
                                                                       "verified", None),
    "a 32-bit member": ("pa_narrow", row("pa_narrow"), "unsupported", "unsupported scalar comparison operand"),
    "a conversion to a signed type": ("pa_signed", row("pa_signed"), "unsupported", "unsupported scalar condition"),
    "a formal compared without a size declaration": (
        "pa_guard_add", row("pa_guard_add", inputs=[{"parameter": 1, "kind": "byte_source"},
                                                    {"parameter": 2, "kind": "byte_source"}]),
        "unsupported", "provider formal type differs from its contract"),
}

# label -> a --target for both routes (only the pinned native target is admitted)
TARGETS = {"another target configuration (LLP64: size_t is unsigned long long)": "x86_64-pc-windows-msvc"}

# (label, verified case, graph replacements, contract changes): consistent for both engines, wrong for
# the source or the contract.
BOUNDED = "max_size > 0 && len > max_size - len (bounded append prefix)"
GROWTH = "buf_on_data cab77b02 lines 15-32 (guard, limits, capacity growth), transcribed"
SWAPPED = [{"parameter": 1, "kind": "size"}, {"parameter": 2, "kind": "byte_source"}]
MUTATIONS = [
    ("a subtrahend constant changed", "n - 1 after n > 0", [(" c:1 ", " c:0 ")], None),
    ("a guard's constant changed", BOUNDED, [("compare_branch lt v:7 c:1 ", "compare_branch lt v:7 c:2 ")], None),
    ("a comparison operand substituted (cap for cap - len)", "cap - len (len <= cap)",
     [("compare_branch gt v:8 v:14 ", "compare_branch gt v:8 v:10 ")], None),
    ("the size formal replaced by len's entry value", "cap - len (len <= cap)",
     [("compare_branch gt v:8 v:14 ", "compare_branch gt v:12 v:14 ")], None),
    ("addition operands in the other order", BOUNDED, [("value_add 28 v:26 v:12 ", "value_add 28 v:12 v:26 ")], None),
    # M2d: the capacity growth.
    ("a doubling factor changed", GROWTH, [("value_mul 39 v:37 c:2 40 ", "value_mul 39 v:37 c:1 40 ")], None),
    ("a quotient's divisor changed", GROWTH, [("value_div 35 c:18446744073709551615 c:2 36 ",
                                               "value_div 35 c:18446744073709551615 c:4 36 ")], None),
    ("an assignment's source substituted (need for cap * 2)", GROWTH,
     [("value_set 32 39 @20", "value_set 32 30 @20")], None),
    ("an assignment dropped", GROWTH, [("  value_set 32 45 @24\n", "")], None),
    ("formal kinds swapped in the contract and the growth graph", GROWTH,
     [("provider_input 1 byte_source\nprovider_input 2 size\n", "provider_input 1 size\nprovider_input 2 byte_source\n"),
      ("input_value 2 8 9", "input_value 1 8 9")], dict(inputs=SWAPPED)),
    ("formal kinds swapped in the contract and the graph", "cap - len (len <= cap)",
     [("provider_input 1 byte_source\nprovider_input 2 size\n", "provider_input 1 size\nprovider_input 2 byte_source\n"),
      ("input_value 2 8 9", "input_value 1 8 9")], dict(inputs=SWAPPED)),
]

def args():
    return sum((["-I", str(i)] for i in INCLUDES), [])


def contracts(work, label, contract):
    rows = json.loads(json.dumps(interfaces["pool"])) + [contract]
    # Distinct labels get distinct files (a truncated label could collide with its " source" twin).
    path = Path(work) / (__import__("hashlib").sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def reference(path, name, fixture, extra=()):
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (fixture + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, *args(), *extra], capture_output=True, text=True,
                         timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native_route(path, name, source, extra=()):
    run = subprocess.run([opts.crust, "verify", "--function", name, "--contracts", path, *args(), *extra, source],
                         capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def first_diagnostic(text):
    return next((line.split("error: ", 1)[1] for line in (text or "").splitlines() if "error: " in line),
                (text or "").strip())


LENGTHS = ["0", "1", "26", "27", "59", "SIZE_MAX - 1", "SIZE_MAX"]


def execute(work, fixture, contract):
    """Concrete corroboration over boundary inputs that satisfy the entry relations (len 5; cap 32, and
    also 2^63 when the child is null; max_size 0 or 64; child live and null). The fixture alone is compiled with
    -fsanitize=unsigned-integer-overflow, so any wrap in its arithmetic aborts. Returns which inputs wrap
    and whether the caller's record stayed intact (every byte, for a shared receiver)."""
    folder = Path(tempfile.mkdtemp(dir=work))
    shared_mode = contract["permissions"][0]["permission"] == "shared"
    (folder / "main.c").write_text(
        '#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include "limited.h"\n' +
        f"int {fixture}(struct vbase *, const char *, size_t);\nint ti_outstanding(void);\n"
        "int main(int argc, char **argv) {\n  int live = atoi(argv[1]); size_t max = strtoull(argv[2], 0, 10);\n"
        "  size_t len = strtoull(argv[3], 0, 10); size_t cap = strtoull(argv[4], 0, 10);\n"
        "  PoolAllocator pool = {1};\n  LimitBuf *b = pool_alloc(&pool, sizeof(LimitBuf));\n"
        "  b->alloc = &pool; b->len = 5; b->cap = cap; b->max_size = max; b->small = 1; b->signed_len = 2;\n"
        "  b->data = live ? pool_alloc(&pool, 32) : NULL;\n  LimitBuf before;\n  memcpy(&before, b, sizeof before);\n"
        f'  static const char bytes[1] = {{0}};\n  int r = {fixture}(&b->base, bytes, len);\n'
        "  if (b->alloc != before.alloc) return 100;\n" +
        ("  if (memcmp(&before, b, sizeof before)) return 101;\n" if shared_mode else "") +
        "  if (b->data && (b->data != before.data || b->cap != before.cap)) return 102;\n"
        "  if (b->data) pool_free(b->alloc, b->data, b->cap);\n  pool_free(&pool, b, sizeof(LimitBuf));\n"
        '  printf("%d %d\\n", r, ti_outstanding());\n  return 0;\n}\n')
    binary = folder / fixture
    sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    common = ["-std=c11", "-g", "-O0", "-Wno-unused-variable", *[f"-I{i}" for i in INCLUDES]]
    steps = [[opts.clang, *common, *sanitize, "-fsanitize=unsigned-integer-overflow", "-c",
              here / "fixtures" / (fixture + ".c"), "-o", folder / "fixture.o"],
             [opts.clang, *common, *sanitize, folder / "main.c", folder / "fixture.o", shared / "src/allocators.c",
              "-o", binary]]
    for step in steps:
        built = subprocess.run(step, capture_output=True, text=True)
        if built.returncode:
            return "uncompilable: " + built.stderr[-200:]
    wraps, intact = [], True
    # A live child has 32 bytes (cap 32); with a null child, cap is only a number satisfying the entry
    # relations, and may also be 2^63 (len 5 <= cap).
    for live, caps in (("1", ("32",)), ("0", ("32", str(2 ** 63)))):
        for cap in caps:
          for limit in ("0", "64"):
            for length in LENGTHS:
                value = str(eval(length.replace("SIZE_MAX", str(2 ** 64 - 1))))
                run = subprocess.run([binary, live, limit, value, cap], capture_output=True, text=True, timeout=60)
                if "unsigned integer overflow" in run.stderr:
                    wraps.append(f"max_size={limit} len={length}" + (" cap=2^63" if cap != "32" else ""))
                elif ("ERROR: AddressSanitizer" in run.stderr or "runtime error" in run.stderr or run.returncode
                      or run.stdout.split()[1:] != ["0"]):
                    intact = False
    return {"wraps": sorted(set(wraps)), "intact": intact}


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def python_trace(fixture, name, rows, graph, parse_rows):
    source = here / "fixtures" / (fixture + ".c")
    rows, parse_rows = [normalize(r) for r in rows], [normalize(r) for r in parse_rows]
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(parse_rows).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def native_trace(work, fixture, name, rows_path, graph):
    g = Path(work) / "mutated.ir"
    g.write_text(graph)
    run = subprocess.run([opts.crust, "correspond", "--function", name, "--contracts", rows_path, "--graph", g,
                          *args(), here / "fixtures" / (fixture + ".c")], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, graphs = {}, [], {}
    for label, (fixture, contract, expected, reason) in CASES.items():
        path, _ = contracts(work, label, contract)
        extra = ["--target", TARGETS[label]] if label in TARGETS else []
        p = reference(path, contract["function"], fixture, extra)
        n = native_route(path, contract["function"], here / "fixtures" / (fixture + ".c"), extra)
        r = {"python": p.get("status"), "native": n.get("status"),
             "reason": first_diagnostic(p.get("reason")), "native_reason": first_diagnostic(n.get("reason"))}
        if expected == "verified":
            lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
            graphs[label] = (p.get("lowering") or {}).get("ir", "")
            r["identical"] = ((p.get("lowering") or {}).get("ir") == (n.get("lowering") or {}).get("ir") and
                              p.get("requires") == n.get("trusted_premises") and p.get("ensures") == n.get("ensures")
                              and p.get("source_correspondence") == n.get("source_correspondence"))
            r["execution"] = execute(work, fixture, contract)
            ok = (p.get("status") == "verified_with_trust" and lean == "accepted" and
                  n.get("status") == "native_verified" and r["identical"] and
                  r["execution"] == {"wraps": [], "intact": True})
            (opts.results / f"{fixture}.{contract['permissions'][0]['permission']}.receipt.json").write_text(
                json.dumps(p, indent=2, sort_keys=True) + "\n")
        else:
            ok = (p.get("status") == n.get("status") == expected and (reason or "") in r["reason"] and
                  r["reason"] == r["native_reason"])
            if expected == "rejected":
                # Not a pass condition: a refusal is sound whether or not a wrap is reachable; this records
                # which refusals are witnessed concretely and which are the procedure's conservatism.
                r["execution"] = execute(work, fixture, contract)
        r["qualified"] = bool(ok)
        report[label] = r
        print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(r)[:300]}")
        if not ok:
            failures.append(label)

    report["mutations"] = {}
    for label, case, replacements, contract_change in MUTATIONS:
        fixture, contract, _, _ = CASES[case]
        graph = graphs[case]
        for before, after in replacements:
            assert before in graph, (label, before)
            graph = graph.replace(before, after)
        kernel, lean = engines(work, graph)
        corrupted = dict(contract, **(contract_change or {}))
        rows_path, rows = contracts(work, label, corrupted)
        _, own = contracts(work, label + " source", contract)
        py = python_trace(fixture, contract["function"], rows, graph, own)
        na = native_trace(work, fixture, contract["function"], rows_path, graph)
        same = all(py.get(k) == na.get(k) for k in ("needs", "refused", "result", "binding", "paths"))
        ok = kernel == "accepted" and lean == "accepted" and bool(py.get("refused")) and same
        report["mutations"][label] = {"kernel": kernel, "lean": lean, "python": py.get("refused"),
                                      "native": na.get("refused"), "identical_traces": same}
        print(f"{'ok  ' if ok else 'FAIL'} {label}: kernel {kernel}, Lean {lean}, correspondence "
              f"{py.get('refused')!r} (traces identical: {same})")
        if not ok:
            failures.append("mutation " + label)

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else
          f"All {len(CASES)} path-arithmetic cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
