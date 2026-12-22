"""C9: records with unmodeled enum and function-pointer members (source level), both routes.

C9 extends P5's unmodeled-storage abstraction (nested records and arrays) to enum and function-pointer members of
a record provider's container: no member row, cell, evidence or authority; only the record's complete configured
size and alignment cover their bytes; no access to them is admitted; no premise or guarantee names them. The
same classification in the configured binder and in both independent correspondence checkers. No transition,
premise or graph form is new. Synthetic fixtures; nothing here is production evidence.

The direct-record comparison and storage controls reuse the DC1/DC2 harness.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "kernel", "kernel_fault", "driver", "crust", "lean", "modules", "results", "system"):
    cli.add_argument("--" + flag.replace("_", "-"), dest=flag, required=True, type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
shared = root / "tests/contracts/typed_instances"
resize_here = root / "tests/contracts/receiver_resize"
INCLUDES = [here / "include", root / "tests/contracts/direct_records/include", shared / "include", resize_here / "include", root / "tests/contracts/consumed_records/include",
            root / "tests/contracts/entry_scalars/include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
RESIZE = json.loads((resize_here / "interfaces.json").read_text())["pool_realloc"]
RESIZE5 = dict(RESIZE, parameter=dict(RESIZE["parameter"], preserves="prefix"))
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
REL = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
SOURCE = {"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": True, "unshared": True}
DIRECT = dict(designation="direct", container="PartBuf", alignment=8, descriptor="alloc", owned="data",
              nullable=False, extent="cap")


def append_row(name="pr_append", permission="exclusive", entry=None, inputs=True):
    e = dict(DIRECT, scalars=["len", "cap", "max_size"], relations=REL, exit_relations=REL, initialized="len")
    e.update(entry or {})
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}], "effects": [], "result": {"scalar": True},
            "entry": {k: v for k, v in e.items() if v is not None},
            **({"inputs": [SOURCE, {"parameter": 2, "kind": "size"}]} if inputs else {})}


def reader_row(name, permission="shared", entry=None):
    e = dict(DIRECT, scalars=["len", "cap"])
    e.update(entry or {})
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}], "effects": [], "result": {"scalar": True},
            "entry": {k: v for k, v in e.items() if v is not None}}


def raw(row, **change):
    """A pre-normalized row (normalize passes rows without `permissions` through unchanged), edited."""
    n = normalize(row)
    n["parameter"] = dict(n["parameter"], **change)
    return n


NOT_MODELED = "outside the modeled layout"
EMBEDDED_ROW = None
CASES = {
    # label: (fixture, row, expected status, reason fragment)
    "a direct append beside unused enum and function-pointer members": (
        "pr_append", append_row("pr_append"), "verified", None),
    "the same on the embedded designation (P5 route)": (
        "pr_embedded_append", append_row("pr_embedded_append", entry={"designation": None, "first_member": "base",
                                                                         "container": "PartEmbedded"}),
        "verified", None),
    "a const shared reader of tracked fields only": ("pr_check", reader_row("pr_check"), "verified", None),
    "a read of an unmodeled enum member": ("pr_read_enum", reader_row("pr_read_enum"), "unsupported", None),
    "a write of an unmodeled enum member": (
        "pr_write_enum", reader_row("pr_write_enum", permission="exclusive"), "unsupported", None),
    "an invocation through an unmodeled function-pointer member": (
        "pr_call_fn", reader_row("pr_call_fn", permission="exclusive"), "unsupported", None),
    "the address of an unmodeled member escapes": (
        "pr_escape", reader_row("pr_escape", permission="exclusive"), "unsupported", None),
    "a whole-record memset": ("pr_whole", reader_row("pr_whole", permission="exclusive"), "unsupported", None),
    "a whole-record copy": ("pr_copy", reader_row("pr_copy"), "unsupported", None),
    "an unmodeled member named as an entry scalar (an unjustified premise)": (
        "pr_check", reader_row("pr_check", entry={"scalars": ["len", "cap", "mode"]}), "unsupported", None),
    "an unmodeled member named as the extent": (
        "pr_check", reader_row("pr_check", entry={"extent": "notify", "scalars": ["len", "cap"]}), "unsupported", None),
    "an unmodeled member named as the owned child": (
        "pr_check", reader_row("pr_check", entry={"owned": "on_full"}), "unsupported", None),
}
FIXTURE_DIR = {}


def source_of(fixture):
    return FIXTURE_DIR.get(fixture, here / "fixtures") / (fixture + ".c")


def args():
    return sum((["-I", str(i)] for i in INCLUDES), []) + ["--system", str(opts.system)]


def contracts(work, label, row, fixture=None):
    # The resize interface row only where the fixture declares it (a contract row must bind a declaration).
    resizes = fixture is None or "pool_resize.h" in source_of(fixture).read_text()
    rows = json.loads(json.dumps(interfaces["pool"])) + ([RESIZE5] if resizes else []) + [row]
    path = Path(work) / (__import__("hashlib").sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def reference(path, name, fixture):
    run = subprocess.run([opts.driver, "--source", source_of(fixture), "--admit-function", name, "--contracts", path,
                          "--lean", opts.lean, *args()], capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native_route(path, name, fixture):
    run = subprocess.run([opts.crust, "verify", "--function", name, "--contracts", path, *args(), source_of(fixture)],
                         capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def first_diagnostic(text):
    return next((line.split("error: ", 1)[1] for line in (text or "").splitlines() if "error: " in line),
                (text or "").strip())


def rebased(kernel_ir):
    """The native normal-versus-rebased entry comparison (the Lean witnesses' three facts)."""
    out = {}
    for label, extra in (("canonical", {}), ("rebased_raw", {"CRUST_REBASE_ROOT": "40"}),
                         ("rebased_normalized", {"CRUST_REBASE_ROOT": "40", "CRUST_REBASE_NORMALIZE": "1"})):
        run = subprocess.run([opts.kernel_fault], input=kernel_ir, capture_output=True, text=True, timeout=60,
                             env=dict(os.environ, **extra))
        out[label] = "accepted" if run.returncode == 0 else (run.stdout + run.stderr).split()[0]
    return out


STORAGE = {
    "stack": "PartBuf local; PartBuf *b = &local;",
    "static": "static PartBuf object; PartBuf *b = &object;",
    "embedded": "static struct { int tag; PartBuf inner; } holder; PartBuf *b = &holder.inner;",
    "heap": "PartBuf *b = malloc(sizeof(PartBuf));",
}


def execute(work, storage):
    """Concrete runs of pr_append on a direct record with unmodeled members in the given storage (len 5, cap 32, max_size 0 and 64, a live
    32-byte child of 7s), realloc succeeding and failing (injected). On a nonzero result the record is the entry's;
    on 0, len <= cap and the first len bytes are the entry's 7s then the copied 9s. The record's own storage is never
    passed to the allocator (the pool checks every release); nothing leaks."""
    folder = Path(tempfile.mkdtemp(dir=work))
    (folder / "main.c").write_text(
        '#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include "partial.h"\n'
        '#include "pool_resize.h"\nint pr_append(PartBuf *, const char *, size_t);\nint ti_outstanding(void);\n'
        "void ti_fail_acquisition(int);\n"
        "int main(int argc, char **argv) {\n  size_t max = strtoull(argv[1], 0, 10);\n"
        "  size_t len = strtoull(argv[2], 0, 10); int fail = atoi(argv[3]);\n"
        "  size_t have = len <= 4096 ? len : 1;\n  char *source = malloc(have ? have : 1);\n"
        "  memset(source, 9, have ? have : 1);\n  PoolAllocator pool = {1};\n"
        f"  {STORAGE[storage]}\n"
        "  b->alloc = &pool; b->len = 5; b->cap = 32; b->max_size = max; b->mode = PR_BUSY; b->on_full = 0; b->notify = 0;\n"
        "  b->data = pool_alloc(&pool, 32);\n  memset(b->data, 7, 32);\n  PartBuf before;\n"
        "  memcpy(&before, b, sizeof before);\n  if (fail) ti_fail_acquisition(0);\n"
        "  int r = pr_append(b, source, len);\n  ti_fail_acquisition(-1);\n"
        "  if (r != 0 && memcmp(&before, b, sizeof before)) return 101;\n"
        "  if (r == 0 && b->len > b->cap) return 102;\n"
        "  if (r == 0 && b->max_size > 0 && b->len > b->max_size) return 103;\n"
        "  for (size_t i = 0; r == 0 && i < b->len; ++i)\n"
        "    if (b->data[i] != (i >= 5 && i < 5 + len ? 9 : 7)) return 105;\n"
        "  if (b->alloc != &pool) return 104;\n  if (b->mode != PR_BUSY || b->notify) return 106;\n  pool_free(b->alloc, b->data, b->cap);\n"
        + ("  free(b);\n" if storage == "heap" else "") +
        '  free(source);\n  printf("%d %d\\n", r, ti_outstanding());\n  return 0;\n}\n')
    binary = folder / storage
    sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    common = ["-std=c11", "-g", "-O0", "-Wno-unused-variable", *[f"-I{i}" for i in INCLUDES]]
    steps = [[opts.clang, *common, *sanitize, "-fsanitize=unsigned-integer-overflow", "-c", source_of("pr_append"),
              "-o", folder / "fixture.o"],
             [opts.clang, *common, *sanitize, folder / "main.c", folder / "fixture.o", shared / "src/allocators.c",
              resize_here / "src/pool_resize.c", "-o", binary]]
    for step in steps:
        built = subprocess.run(step, capture_output=True, text=True)
        if built.returncode:
            return "uncompilable: " + built.stderr[-300:]
    faults, intact, outcomes = [], True, set()
    for limit in ("0", "64"):
        for length in ("0", "1", "26", "27", "28", "59", str(2 ** 64 - 6), str(2 ** 64 - 1)):
            for fail in ("0", "1"):
                run = subprocess.run([binary, limit, length, fail], capture_output=True, text=True, timeout=60)
                if "ERROR: AddressSanitizer" in run.stderr or "runtime error" in run.stderr:
                    faults.append(f"max_size={limit} len={length} fail={fail}")
                elif run.returncode or run.stdout.split()[1:] != ["0"]:
                    intact = False
                else:
                    outcomes.add((run.stdout.split()[0], fail))
    return {"faults": faults, "intact": intact,
            "outcomes": sorted(f"{'injected failure' if f == '1' else 'success'} -> {r}" for r, f in outcomes)}


def python_trace(fixture, name, rows, graph, parse_rows):
    source = source_of(fixture)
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
                          *args(), source_of(fixture)], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


APPEND = "a direct append beside unused enum and function-pointer members"
READER = "a const shared reader of tracked fields only"
# label: (case, graph edit, contract edit, expected refusal fragment, source fixture for the trace)
MUTATIONS = [
    ("a tracked member's offset moved into an unmodeled member's bytes (overlapping footprints)", READER,
     lambda g: re.sub(r"(typed_record \S+ \S+ \S+ \S+ \S+ \S+ )ulong:64:24:8", r"\1ulong:64:8:8", g), None, None,
     None),
    ("the configured record size changed (incorrect layout)", READER,
     lambda g: re.sub(r"typed_record 0 (\d+) ", lambda m: f"typed_record 0 {int(m.group(1)) + 8} ", g, count=1), None,
     None, None),
    ("the enum declared a modeled member in the graph's layout row (coordinated graph and layout corruption)",
     READER, lambda g: re.sub(r"(typed_record \S+ \S+ \S+ \S+ desc:64:0:8 )", r"\1uint:32:8:4 ", g, count=1), None,
     "configured record layout differs from the source declaration", None),
    ("the source comparison changes from > to >= with the genuine graph kept",
     READER, None, None, "value member load differs", "pr_check_mutated"),
    ("source reverses the loads and graph redirects cap to mode's bytes", READER,
     lambda g: g.replace("ulong:64:32:8", "ulong:64:8:8", 1), None,
     "configured record layout differs from the source declaration", "pr_check_mode"),
]
UNMODELED = ("mode", "on_full", "notify")


def no_unmodeled_guarantee(receipt):
    """No premise or guarantee names an unmodeled member, and no premise or guarantee is new for C9."""
    text = " ".join(receipt.get("requires", []) + receipt.get("ensures", []))
    return not any(re.search(r"R->%s\b|\b%s\b" % (m, m), text) for m in UNMODELED)


def receipt_claims_no_root_allocation(receipt):
    lines = receipt.get("requires", []) + receipt.get("ensures", [])
    return (any("E1d record" in x and "not premised to be an allocation" in x for x in lines) and
            not any(".entry.E1 record" in x or "R and its child were captured from I" in x or
                    "is a live allocation holding" in x for x in lines) and
            any("no allocation of the record is claimed" in x for x in receipt.get("ensures", [])))


with tempfile.TemporaryDirectory() as work:
    report, failures, graphs = {}, [], {}
    for label, (fixture, row, expected, reason) in CASES.items():
        path, _ = contracts(work, label, row, fixture)
        p = reference(path, row["function"], fixture)
        n = native_route(path, row["function"], fixture)
        r = {"python": p.get("status"), "native": n.get("status"),
             "reason": first_diagnostic(p.get("reason")), "native_reason": first_diagnostic(n.get("reason"))}
        if expected == "verified":
            lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
            graphs[label] = (p.get("lowering") or {}).get("ir", "")
            r["identical"] = ((p.get("lowering") or {}).get("ir") == (n.get("lowering") or {}).get("ir") and
                              p.get("requires") == n.get("trusted_premises") and p.get("ensures") == n.get("ensures")
                              and p.get("source_correspondence") == n.get("source_correspondence"))
            r["no_root_allocation_claimed"] = receipt_claims_no_root_allocation(p) if row["entry"].get("designation") \
                else True
            r["no_unmodeled_guarantee"] = no_unmodeled_guarantee(p)
            r["layout_row"] = next((l for l in (p.get("lowering") or {}).get("ir", "").splitlines()
                                    if l.startswith("typed_record")), None)
            r["rebased"] = rebased((n.get("lowering") or {}).get("kernel_ir") or (p.get("lowering") or {}).get("ir", ""))
            ok = (p.get("status") == "verified_with_trust" and lean == "accepted" and
                  n.get("status") == "native_verified" and r["identical"] and r["no_root_allocation_claimed"] and
                  r["no_unmodeled_guarantee"] and
                  r["rebased"] == {"canonical": "accepted", "rebased_raw": "CR006", "rebased_normalized": "accepted"})
            if fixture == "pr_append":
                r["storage"] = {s: execute(work, s) for s in STORAGE}
                ok = ok and all(isinstance(x, dict) and not x["faults"] and x["intact"] and
                                {"injected failure -> -1", "success -> 0"} <= set(x["outcomes"])
                                for x in r["storage"].values())
            (opts.results / f"{fixture}.{row['permissions'][0]['permission']}.receipt.json").write_text(
                json.dumps(p, indent=2, sort_keys=True) + "\n")
        else:
            ok = (p.get("status") == n.get("status") == expected and (reason or "") in r["reason"] and
                  r["reason"] == r["native_reason"])
        r["qualified"] = bool(ok)
        report[label] = r
        print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(r)[:400]}")
        if not ok:
            failures.append(label)

    report["mutations"] = {}
    for label, case, graph_edit, entry_change, reason, alternate in MUTATIONS:
        fixture, row, _, _ = CASES[case]
        trace_fixture = alternate or fixture
        graph = graphs.get(case, "")
        if graph_edit:
            changed = graph_edit(graph)
            assert changed != graph, label
            graph = changed
        corrupted = json.loads(json.dumps(row))
        if entry_change:
            corrupted["entry"].update(entry_change)
            corrupted = raw(row, **entry_change)
        rows_path, rows = contracts(work, label, corrupted, fixture)
        _, own = contracts(work, label + " source", row, fixture)
        py = python_trace(trace_fixture, row["function"], rows, graph, own)
        na = native_trace(work, trace_fixture, row["function"], rows_path, graph)
        same = all(py.get(k) == na.get(k) for k in ("needs", "refused", "result", "binding", "paths"))
        ok = bool(py.get("refused")) and (reason or "") in str(py.get("refused")) and same
        report["mutations"][label] = {"python": py.get("refused"), "native": na.get("refused"),
                                      "identical_traces": same}
        print(f"{'ok  ' if ok else 'FAIL'} {label}: correspondence {py.get('refused')!r} (traces identical: {same})")
        if not ok:
            failures.append("mutation " + label)

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else
          f"All {len(CASES)} partial-record cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
