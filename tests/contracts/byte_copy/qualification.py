"""Symbolic byte copy (M5, source level).

`memcpy(r->m + OFF, src, N);` into an exclusive borrowed receiver's owned child m (C byte arithmetic on a
char pointer), from a byte-source formal whose trusted caller premises are declared separately in the
contract (`region` (its readable, initialized extent, the value of a declared `size` formal, valid
throughout the invocation), `disjoint`, `unshared`); OFF and N size_t values. Lowered to the checked
end `value_add END OFF N` and `copy_bytes CHILD OFF N END SRC`. Synthetic fixtures over the bounded
buffer; nothing here is production evidence. For each case:

  * both routes (Python/Lean reference and native) with the same status and refusal; for a verified
    case, identical graphs, premises, guarantees and correspondence records, Lean replay accepted;
  * concrete runs of every fixture under AddressSanitizer and the unsigned-overflow sanitizer, the
    source buffer allocated with exactly the declared length (an over-read traps), with reallocation
    succeeding and failing (injected): len <= cap, (max_size > 0 => len <= max_size), and the first len
    bytes of the child are the copied bytes at the copy's offset and the entry's bytes elsewhere;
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
for flag in ("clang", "audit", "kernel", "driver", "crust", "lean", "modules", "results", "system"):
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

RELATIONS = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
LE = [RELATIONS[0]]
SOURCE = {"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": True, "unshared": True}


def row(name, permission="exclusive", exits=LE, initialized=True, source=SOURCE, r5=False):
    entry = dict(ENTRY, **({"exit_relations": list(exits)} if exits else {}),
                 **({"initialized": "len"} if initialized else {}))
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}], "effects": [], "result": {"scalar": True},
            "entry": entry, "inputs": [source, {"parameter": 2, "kind": "size"}], "r5": r5}


def without(*keys):
    return {k: v for k, v in SOURCE.items() if k not in keys}


DEST = "copy end not established within the destination's extent"
SRC = "copy length not established within the source's declared extent"
GAP = "copy offset not established within the initialized prefix (a gap)"
NO_EVIDENCE = "copy into a child without initialized-prefix evidence (a gap)"
WRAP = "unsigned addition not established without wrap"
PREFIX = "declared initialized prefix not established"
KEEL = "buf_on_data ee63966 lines 8-42 (guards, growth, reallocation, copy, length update), transcribed"
ROOM = "an append after the length and room tests (exact boundary)"
# label: (fixture, contract row, expected status, reason fragment)
FORTIFIED = "unsupported copy: memcpy into an exclusive receiver's owned member with path facts"
CASES = {
    # The fortified form: exactly the configured header's `__builtin___memcpy_chk(D, S, N,
    # __builtin_object_size(D, 0))` (every fixture's memcpy expands to it), and the plain call.
    "the plain library memcpy (the fortifying macro undefined)": (
        "bc_plain_memcpy", row("bc_plain_memcpy"), "verified", None),
    "a fortified copy whose object-size query names another expression": (
        "bc_chk_other_object", row("bc_chk_other_object"), "unsupported", FORTIFIED),
    "a fortified copy whose object-size query has type 1": (
        "bc_chk_type1", row("bc_chk_type1"), "unsupported", FORTIFIED),
    ROOM: ("bc_append_room", row("bc_append_room"), "verified", None),
    KEEL: ("bc_keel_append", row("bc_keel_append", exits=RELATIONS, r5=True), "verified", None),
    "the transcription without R5 (the replacement has no prefix evidence: a gap)": (
        "bc_keel_append", row("bc_keel_append", exits=RELATIONS), "rejected", NO_EVIDENCE),
    "a copy over the initialized prefix (offset 0, n <= len), len unchanged": (
        "bc_within_prefix", row("bc_within_prefix"), "verified", None),
    "a destination that may be too small (no room test)": ("bc_no_room", row("bc_no_room"), "rejected", DEST),
    "offset plus length may wrap (no test)": ("bc_unguarded", row("bc_unguarded"), "rejected", WRAP),
    "a length beyond the source's declared extent (n + 1)": ("bc_source_long", row("bc_source_long"), "rejected",
                                                            SRC),
    "a gap: the copy at len + 1": ("bc_gap", row("bc_gap"), "rejected", GAP),
    "the final length beyond the copied bytes (len += n + 1)": ("bc_len_beyond", row("bc_len_beyond"), "rejected",
                                                               PREFIX),
    "a shared receiver (no destination authority)": ("bc_append_room", row("bc_append_room", permission="shared"),
                                                     "unsupported", None),
    "no source region premise (the source is only a pointer value)": (
        "bc_append_room", row("bc_append_room", source=without("region")), "unsupported",
        "provider formal data outside its admitted use"),
    "no non-overlap premise": ("bc_append_room", row("bc_append_room", source=without("disjoint")), "unsupported",
                               None),
    "no interference premise": ("bc_append_room", row("bc_append_room", source=without("unshared")), "unsupported",
                                None),
    "a region declared on the size formal (inconsistent)": (
        "bc_append_room", dict(row("bc_append_room"), inputs=[{"parameter": 1, "kind": "byte_source"},
                                                             {"parameter": 2, "kind": "size", "region": {"length": 2}}]),
        "unsupported", None),
}

TARGETS = {}


def substitute(pattern, make):
    def edit(graph):
        m = re.search(pattern, graph)
        return [(m.group(0), make(m))]
    return edit


MUTATIONS = [
    ("the copy's site moved (another line)", ROOM,
     substitute(r"(copy_bytes \d+ \d+ \d+ \d+ \d+) @(\d+)", lambda m: f"{m.group(1)} @{int(m.group(2)) + 1}"), None),
    ("the checked end's operands swapped (n + off: the same value)", ROOM,
     substitute(r"value_add (\d+) v:(\d+) v:(\d+) (\d+) @(\d+)\n  copy_bytes",
                lambda m: f"value_add {m.group(1)} v:{m.group(3)} v:{m.group(2)} {m.group(4)} @{m.group(5)}\n  copy_bytes"),
     None),
    ("the length update dropped", ROOM, substitute(r"  store_value 1 0 2 256 \d+ @\d+\n", lambda m: ""), None),
    ("a premise in the graph the contract does not declare (unshared)", ROOM, [],
     dict(inputs=[without("unshared"), {"parameter": 2, "kind": "size"}])),
]


def args():
    return sum((["-I", str(i)] for i in INCLUDES), []) + ["--system", str(opts.system)]


def contracts(work, label, contract):
    contract = dict(contract)
    r5 = contract.pop("r5", False)
    rows = json.loads(json.dumps(interfaces["pool"])) + [RESIZE5 if r5 else RESIZE, contract]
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


# The copy's offset in each fixture (the entry length, 5, unless stated): on 0, the first len bytes of the
# child are the copied 9s at [offset, offset + n) and the entry's 7s elsewhere.
AT = {"bc_within_prefix": 0}
LENGTHS = ["0", "1", "26", "27", "28", "59", "SIZE_MAX - 5", "SIZE_MAX"]


def execute(work, fixture, contract):
    """Concrete runs (len 5, cap 32, max_size 0 and 64, a live 32-byte child whose bytes are 7) with the
    reallocation succeeding and failing (injected). The source holds exactly n bytes (value 9), allocated
    with that length (one byte when n is beyond the harness's size), so an over-read traps. On a nonzero
    result the record is byte-for-byte the entry's; on 0, len <= cap and (max_size > 0 => len <= max_size)
    hold in memory, and the first len bytes of the child are the 9s at the copy's offset and 7s elsewhere. The
    child is then released with the recorded capacity (the pool checks it), and nothing leaks."""
    folder = Path(tempfile.mkdtemp(dir=work))
    entry = contract["entry"]
    exits = entry.get("exit_relations", [])
    checks = (("  if (r == 0 && b->len > b->cap) return 102;\n" if {"le": ["len", "cap"]} in exits else "") +
              ("  if (r == 0 && b->max_size > 0 && b->len > b->max_size) return 103;\n"
               if {"le": ["len", "max_size"], "if_positive": "max_size"} in exits else "") +
              (f"  for (size_t i = 0; r == 0 && i < b->len; ++i)\n"
               f"    if (b->data[i] != (i >= {AT.get(fixture, 5)} && i < {AT.get(fixture, 5)} + len ? 9 : 7)) return 105;\n"
               if entry.get("initialized") else ""))
    (folder / "main.c").write_text(
        '#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include "limited.h"\n'
        '#include "pool_resize.h"\n' +
        f"int {fixture}(struct vbase *, const char *, size_t);\nint ti_outstanding(void);\n"
        "void ti_fail_acquisition(int);\n"
        "int main(int argc, char **argv) {\n  size_t max = strtoull(argv[1], 0, 10);\n"
        "  size_t len = strtoull(argv[2], 0, 10); int fail = atoi(argv[3]);\n"
        "  size_t have = len <= 4096 ? len : 1;\n  char *source = malloc(have ? have : 1);\n"
        "  memset(source, 9, have ? have : 1);\n"
        "  PoolAllocator pool = {1};\n  LimitBuf *b = pool_alloc(&pool, sizeof(LimitBuf));\n"
        "  b->alloc = &pool; b->len = 5; b->cap = 32; b->max_size = max; b->small = 1; b->signed_len = 2;\n"
        "  b->data = pool_alloc(&pool, 32);\n  memset(b->data, 7, 32);\n  LimitBuf before;\n"
        "  memcpy(&before, b, sizeof before);\n  if (fail) ti_fail_acquisition(0);\n"
        f"  int r = {fixture}(&b->base, source, len);\n"
        "  ti_fail_acquisition(-1);\n"
        "  if (r != 0 && memcmp(&before, b, sizeof before)) return 101;\n" + checks +
        "  if (b->alloc != &pool) return 104;\n"
        "  pool_free(b->alloc, b->data, b->cap);\n  pool_free(&pool, b, sizeof(LimitBuf));\n  free(source);\n"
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
    wraps, faults, intact, outcomes = [], [], True, set()
    for limit in ("0", "64"):
        for length in LENGTHS:
            for fail in ("0", "1"):
                value = str(eval(length.replace("SIZE_MAX", str(2 ** 64 - 1))))
                run = subprocess.run([binary, limit, value, fail], capture_output=True, text=True, timeout=60)
                if "unsigned integer overflow" in run.stderr:
                    wraps.append(f"max_size={limit} len={length}")
                elif "ERROR: AddressSanitizer" in run.stderr:
                    faults.append(f"max_size={limit} len={length}" + (" (injected failure)" if fail == "1" else ""))
                elif "runtime error" in run.stderr or run.returncode or run.stdout.split()[1:] != ["0"]:
                    intact = False
                else:
                    outcomes.add((run.stdout.split()[0], fail))
    return {"wraps": sorted(set(wraps)), "faults": sorted(set(faults)), "intact": intact,
            "outcomes": sorted(f"{'injected failure' if f == '1' else 'success'} -> {r}" for r, f in outcomes)}


RESIZES = {"bc_keel_append"}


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
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [str(opts.system)], scoped_admission=True)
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
          f"All {len(CASES)} byte-copy cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
