"""Receiver child reallocation (M3, source level).

An exclusive borrowed receiver resizes its owned child through the allocator instance that designates
it, with the reallocation contract of Keel's kl_realloc at ee63966 (R1-R4, published) as an assumed
interface (`pool_realloc`, include/pool_resize.h): `T *x = pool_realloc(d, r->child, r->extent, new);`
immediately followed by `if (!x) return K;`, then `r->child = x;` and `r->extent = new;`. Synthetic
fixtures over the bounded buffer (entry_scalars/include/limited.h); nothing here is production evidence.
For each case:

  * both routes (Python/Lean reference and native) with the same status and refusal; for a verified
    case, identical graphs, premises, guarantees and correspondence records, Lean replay accepted;
  * a concrete run of every verified fixture under AddressSanitizer and the unsigned-overflow
    sanitizer, over boundary lengths, with the reallocation succeeding and with it failing (injected):
    on failure the call returns -1 and the child, its capacity and every byte of the record are those
    of the entry; on success the record holds the fresh block with the new capacity, and the pool's
    release of the child with the recorded capacity (exactness checked by the pool) succeeds; no
    allocation leaks;
  * contract and graph corruptions that both engines accept, refused by both correspondence
    checkers with identical traces.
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
INCLUDES = [root / "tests/contracts/entry_scalars/include", root / "tests/contracts/consumed_records/include", shared / "include",
            here / "include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
RESIZE = json.loads((here / "interfaces.json").read_text())["pool_realloc"]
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


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}




def row(name, permission="exclusive", entry=ENTRY, inputs=INPUTS):
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}], "effects": [],
            "result": {"scalar": True}, "entry": entry, "inputs": inputs}


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}


CR008 = "CR008"
FRAGMENT = "buf_on_data ee63966 lines 15-37 (growth, reallocation, install, re-relation), transcribed"
# label: (fixture, contract row, expected status, reason fragment)
CASES = {
    FRAGMENT: ("rr_fragment", row("rr_fragment"), "verified", None),
    "shared receiver": ("rr_fragment", row("rr_fragment", "shared"), "unsupported", None),
    "a nullable child (the reallocation of a possibly null child)": (
        "rr_fragment", row("rr_fragment", entry=dict(ENTRY, nullable=True)), "rejected", CR008),
    "the result's null test missing": ("rr_no_null_test", row("rr_no_null_test"), "unsupported",
                                       "a resize result must be tested by the next statement"),
    "the result never installed": ("rr_not_installed", row("rr_not_installed"), "rejected", CR008),
    "the capacity member not updated": ("rr_extent_not_updated", row("rr_extent_not_updated"), "rejected", CR008),
    "the capacity updated before the install": ("rr_extent_first", row("rr_extent_first"), "rejected", CR008),
    "the old size passed as the length": ("rr_old_is_len", row("rr_old_is_len"), "rejected", CR008),
    "a request that may be zero": ("rr_maybe_zero", row("rr_maybe_zero"), "rejected", CR008),
    "a member read between the reallocation and the install": ("rr_window_load", row("rr_window_load"), "rejected",
                                                               "CR003"),
}

TARGETS = {}

MUTATIONS = [
    ("the old extent substituted (cap loaded at line 16 for the one at line 27)", FRAGMENT,
     [("resize_child 3 50 0 48 32 @27", "resize_child 3 50 0 22 32 @27")], None),
    ("the request and its re-relation substituted (need for new_cap)", FRAGMENT,
     [("resize_child 3 50 0 48 32 @27", "resize_child 3 50 0 48 30 @27"),
      ("store_value 1 0 3 320 32 @30", "store_value 1 0 3 320 30 @30")], None),
    ("the resize site moved", FRAGMENT, [("resize_child 3 50 0 48 32 @27 22 22", "resize_child 3 50 0 48 32 @28 22 22")],
     None),
    ("the install site moved", FRAGMENT, [("move 50 3 @29", "move 50 3 @30")], None),
    ("the re-relation site moved", FRAGMENT, [("store_value 1 0 3 320 32 @30", "store_value 1 0 3 320 32 @29")], None),
    ("the failure outcome bypasses the null test", FRAGMENT,
     [("resize_child 3 50 0 48 32 @27 22 22", "resize_child 3 50 0 48 32 @27 22 23")], None),
]

def args():
    return sum((["-I", str(i)] for i in INCLUDES), [])


def contracts(work, label, contract):
    rows = json.loads(json.dumps(interfaces["pool"])) + [RESIZE, contract]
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
    outcome: on -1 the record is byte-for-byte the entry's; on 0 either the child and capacity are
    unchanged (no growth needed) or the child is a different block whose capacity is the request;
    the child is then released with the recorded capacity (the pool checks it), and nothing leaks."""
    folder = Path(tempfile.mkdtemp(dir=work))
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
        "  if (r != 0 && memcmp(&before, b, sizeof before)) return 101;\n"
        "  if (r == 0 && b->data != before.data && (b->cap == before.cap || b->data[4] != 7)) return 102;\n"
        "  if (r == 0 && b->data == before.data && b->cap != before.cap) return 103;\n"
        "  if (b->alloc != &pool || b->len != 5) return 104;\n"
        "  pool_free(b->alloc, b->data, b->cap);\n  pool_free(&pool, b, sizeof(LimitBuf));\n"
        '  printf("%d %d\\n", r, ti_outstanding());\n  return 0;\n}\n')
    binary = folder / fixture
    sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    common = ["-std=c11", "-g", "-O0", "-Wno-unused-variable", *[f"-I{i}" for i in INCLUDES]]
    steps = [[opts.clang, *common, *sanitize, "-fsanitize=unsigned-integer-overflow", "-c",
              here / "fixtures" / (fixture + ".c"), "-o", folder / "fixture.o"],
             [opts.clang, *common, *sanitize, folder / "main.c", folder / "fixture.o", shared / "src/allocators.c",
              here / "src/pool_resize.c", "-o", binary]]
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
                  {"injected failure -> -1", "success -> 0"} <= set(r["execution"]["outcomes"]))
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
          f"All {len(CASES)} receiver-resize cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
