"""Buffer-state invariants (M4, source level).

Opt-in relational exit obligations (the entry contract's `exit_relations`), the owned child's
initialized prefix (`initialized`, entry premise E10 and exit obligation), the resize interface's
declared content preservation (R5, `"preserves": "prefix"`), and the checked compound addition
`r->m += e;` of a size_t entry scalar. Synthetic fixtures over the bounded buffer; nothing here is
production evidence. For each case:

  * both routes (Python/Lean reference and native) with the same status and refusal; for a verified
    case, identical graphs, premises, guarantees and correspondence records, Lean replay accepted;
  * concrete runs of every verified fixture under AddressSanitizer and the unsigned-overflow
    sanitizer, with the reallocation succeeding and failing (injected): the record keeps
    len <= cap and (max_size > 0 => len <= max_size) in memory, and, where the initialized prefix is
    declared, the first len bytes of the child are the entry's;
  * contract and graph corruptions that both engines accept, refused by both correspondence checkers
    with identical traces.
"""
import argparse
import re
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
INCLUDES = [root / "tests/contracts/entry_scalars/include", root / "tests/contracts/consumed_records/include", shared / "include",
            root / "tests/contracts/receiver_resize/include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
RESIZE = json.loads((root / "tests/contracts/receiver_resize/interfaces.json").read_text())["pool_realloc"]
RESIZE5 = dict(RESIZE, parameter=dict(RESIZE["parameter"], preserves="prefix"))
resize_here = root / "tests/contracts/receiver_resize"
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
RELATIONS = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
ENTRY = dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
             nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=RELATIONS)
INPUTS = [{"parameter": 1, "kind": "byte_source"}, {"parameter": 2, "kind": "size"}]

def row(name, permission="shared", entry=ENTRY, result="void"):
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}],
            "effects": [{"consume": 0}] if permission == "owned" else [], "result": {result: True}, "entry": entry}


LE = [{"le": ["len", "cap"]}]
MAXREL = [{"le": ["len", "max_size"], "if_positive": "max_size"}]


def declared(name, exits=(), initialized=False, permission="exclusive", r5=False):
    entry = dict(ENTRY, **({"exit_relations": list(exits)} if exits else {}),
                 **({"initialized": "len"} if initialized else {}))
    return dict(row(name, permission, entry=entry), r5=r5)


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}




def row(name, permission="exclusive", entry=ENTRY, inputs=INPUTS):
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}], "effects": [],
            "result": {"scalar": True}, "entry": entry, "inputs": inputs}


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}


CR008 = "CR008"
REL = "declared exit relation not established"
PREFIX = "declared initialized prefix not established"
KEEL = "buf_on_data ee63966 lines 15-30 and 40 (without the copy), exit relations len <= cap and max_size > 0 => len <= max_size"
# label: (fixture, contract row, expected status, reason fragment)
CASES = {
    "undeclared: an append bounded only against wrap": ("bi_append_unbounded", declared("bi_append_unbounded"),
                                                        "verified", None),
    "declared len <= cap: the same append (violated at return)": (
        "bi_append_unbounded", declared("bi_append_unbounded", LE), "rejected", REL),
    "declared len <= cap: an append after the room test": ("bi_append_room", declared("bi_append_room", LE),
                                                           "verified", None),
    "declared len <= cap: two returns, one past the capacity": ("bi_two_returns", declared("bi_two_returns", LE),
                                                                "rejected", REL),
    "declared max_size > 0 => len <= max_size: the guard and limit test, then the append": (
        "bi_append_limited", declared("bi_append_limited", MAXREL), "verified", None),
    "declared len <= cap: the limit test alone (no room test)": (
        "bi_append_limited", declared("bi_append_limited", LE), "rejected", REL),
    "+=: unguarded (may wrap)": ("bi_append_overflow", declared("bi_append_overflow"), "rejected",
                                 "unsigned addition not established without wrap"),
    "+=: a shared receiver": ("bi_append_room", declared("bi_append_room", permission="shared"), "unsupported",
                              "operation outside a shared receiver's permission"),
    "+=: an unsigned int operand": ("bi_narrow_operand", declared("bi_narrow_operand"), "unsupported", None),
    KEEL: ("bi_keel_append", declared("bi_keel_append", LE + MAXREL), "verified", None),
    "the same with the initialized prefix declared (the copy is M5)": (
        "bi_keel_append", declared("bi_keel_append", LE + MAXREL, initialized=True, r5=True), "rejected", PREFIX),
    # The goal `len <= new_cap` on the growth path: after equality substitution one elimination step
    # needs 25 x 58 = 1450 pairs, over the limit; the plain-elimination fallback closes it with 840
    # (tests/contracts/path_arithmetic/fallback.py, the production-derived control).
    "R5: growth with len unchanged, len <= cap and the prefix declared (established by the fallback)": (
        "bi_prefix_growth", declared("bi_prefix_growth", LE, initialized=True, r5=True), "verified", None),
    "R5 interface, no declared obligations (lines 15-30)": (
        "bi_prefix_growth", declared("bi_prefix_growth", r5=True), "verified", None),
    "no R5: the resize keeps no prefix evidence": (
        "bi_prefix_growth", declared("bi_prefix_growth", LE, initialized=True), "rejected", PREFIX),
    "R5: growth, then len := the new capacity (claims the new bytes)": (
        "bi_claim_new_bytes", declared("bi_claim_new_bytes", LE, initialized=True, r5=True), "rejected", PREFIX),
}

TARGETS = {}

ROOM = "declared len <= cap: an append after the room test"
R5PLAIN = "R5 interface, no declared obligations (lines 15-30)"
UNDECLARED = "undeclared: an append bounded only against wrap"


def substitute_operand(graph):
    # The addition's second operand (n) replaced by the room-test difference (cap - len): both <= cap - len.
    add = re.search(r"value_add (\d+) v:(\d+) v:(\d+) ", graph)
    sub = re.search(r"value_sub (\d+) v:\d+ v:\d+ \d+ ", graph)
    return [(add.group(0), f"value_add {add.group(1)} v:{add.group(2)} v:{sub.group(1)} ")]


MUTATIONS = [
    ("an exit relation's members altered (cap > 0 => len <= cap)", ROOM,
     [("exit_relation le 2 3\n", "exit_relation le_if_positive 3 2 3\n")], None),
    ("an exit relation header dropped, the contract unchanged", ROOM, [("exit_relation le 2 3\n", "")], None),
    ("the R5 header dropped while the contract claims R5", R5PLAIN, [("resize_preserves_prefix\n", "")], None),
    ("+=: the operand substituted", ROOM, substitute_operand, None),
    ("+=: the member substituted (max_size for len)", UNDECLARED,
     [("store_value 1 0 2 256 ", "store_value 1 0 4 384 ")], None),
]

def args():
    return sum((["-I", str(i)] for i in INCLUDES), [])


def contracts(work, label, contract):
    contract = dict(contract)
    r5 = contract.pop("r5", False)
    rows = json.loads(json.dumps(interfaces["pool"])) + [RESIZE5 if r5 else RESIZE, contract]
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


LENGTHS = ["1", "26", "27", "28", "59", "SIZE_MAX - 5", "SIZE_MAX"]


def execute(work, fixture, contract):
    """Concrete runs (len 5, cap 32, max_size 0 and 64, a live 32-byte child) with the reallocation
    succeeding and failing (injected). Returns which inputs wrap and whether every run kept the stated
    outcome: on a nonzero result the record is byte-for-byte the entry's; on 0, len <= cap and
    (max_size > 0 => len <= max_size) hold in memory and the entry's first bytes are still there; the
    child is then released with the recorded capacity (the pool checks it), and nothing leaks."""
    folder = Path(tempfile.mkdtemp(dir=work))
    entry = contract["entry"]
    exits = entry.get("exit_relations", [])
    checks = (("  if (r == 0 && b->len > b->cap) return 102;\n" if {"le": ["len", "cap"]} in exits else "") +
              ("  if (r == 0 && b->max_size > 0 && b->len > b->max_size) return 103;\n"
               if {"le": ["len", "max_size"], "if_positive": "max_size"} in exits else "") +
              ("  for (size_t i = 0; i < b->len && i < 5; ++i) if (b->data[i] != 7) return 105;\n"
               if entry.get("initialized") else ""))
    (folder / "main.c").write_text(
        '#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include "limited.h"\n'
        '#include "pool_resize.h"\n' +
        f"int {fixture}(struct vbase *, const char *, size_t);\nint ti_outstanding(void);\n"
        "void ti_fail_acquisition(int);\n"
        "int main(int argc, char **argv) {\n  size_t max = strtoull(argv[1], 0, 10);\n"
        "  size_t len = strtoull(argv[2], 0, 10); int fail = atoi(argv[3]);\n"
        "  PoolAllocator pool = {1};\n  LimitBuf *b = pool_alloc(&pool, sizeof(LimitBuf));\n"
        "  b->alloc = &pool; b->len = 5; b->cap = 32; b->max_size = max; b->small = 1; b->signed_len = 2;\n"
        "  b->data = pool_alloc(&pool, 32);\n  memset(b->data, 7, 32);\n  LimitBuf before;\n"
        "  memcpy(&before, b, sizeof before);\n  if (fail) ti_fail_acquisition(0);\n"
        f'  static const char bytes[1] = {{0}};\n  int r = {fixture}(&b->base, bytes, len);\n'
        "  ti_fail_acquisition(-1);\n"
        "  if (r != 0 && memcmp(&before, b, sizeof before)) return 101;\n" + checks +
        "  if (b->alloc != &pool) return 104;\n"
        "  pool_free(b->alloc, b->data, b->cap);\n  pool_free(&pool, b, sizeof(LimitBuf));\n"
        '  printf("%d %d\\n", r, ti_outstanding());\n  return 0;\n}\n')
    binary = folder / fixture
    sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    common = ["-std=c11", "-g", "-O0", "-Wno-unused-variable", *[f"-I{i}" for i in INCLUDES]]
    steps = [[opts.clang, *common, *sanitize, "-fsanitize=unsigned-integer-overflow", "-c",
              here / "fixtures" / (fixture + ".c"), "-o", folder / "fixture.o"],
             [opts.clang, *common, *sanitize, folder / "main.c", folder / "fixture.o", shared / "src/allocators.c",
              resize_here / "src/pool_resize.c", "-o", binary]]
    for step in steps:
        built = subprocess.run(step, capture_output=True, text=True)
        if built.returncode:
            return "uncompilable: " + built.stderr[-200:]
    wraps, intact, outcomes = [], True, set()
    for limit in ("0", "64"):
        for length in LENGTHS:
            for fail in ("0", "1"):
                value = str(eval(length.replace("SIZE_MAX", str(2 ** 64 - 1))))
                run = subprocess.run([binary, limit, value, fail], capture_output=True, text=True, timeout=60)
                if "unsigned integer overflow" in run.stderr:
                    wraps.append(f"max_size={limit} len={length}")
                elif ("ERROR: AddressSanitizer" in run.stderr or "runtime error" in run.stderr or run.returncode
                      or run.stdout.split()[1:] != ["0"]):
                    intact = False
                else:
                    outcomes.add((run.stdout.split()[0], fail))
    return {"wraps": sorted(set(wraps)), "intact": intact,
            "outcomes": sorted(f"{'injected failure' if f == '1' else 'success'} -> {r}" for r, f in outcomes)}


RESIZES = {"bi_keel_append", "bi_prefix_growth", "bi_claim_new_bytes"}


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
                  isinstance(r["execution"], dict) and r["execution"]["wraps"] == [] and r["execution"]["intact"] and
                  ({"injected failure -> -1", "success -> 0"} if fixture in RESIZES else {"success -> 0"})
                  <= set(r["execution"]["outcomes"]))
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
        for before, after in (replacements(graph) if callable(replacements) else replacements):
            assert before in graph, (label, before)
            graph = graph.replace(before, after)
        kernel, lean = engines(work, graph)
        corrupted = dict(contract, **(contract_change or {}))
        if contract_change and "r5" not in contract_change:
            corrupted["r5"] = contract.get("r5", False)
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
          f"All {len(CASES)} buffer-invariant cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
