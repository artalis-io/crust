"""DC1/DC2: direct-container record contracts (source level), both routes.

A borrowed receiver designated directly (`"designation": "direct"`): the formal is the record itself, `T *` with a
shared or exclusive loan, or `const T *` with a shared loan only. The direct premises E1d/E2d/E4d (R is storage of one
complete record, not an allocation; only the owned child carries allocator provenance), justified by
`formal/lean/DirectRecord.lean` (dc1_root_allocation_unobservable). Synthetic fixtures; nothing here is production
evidence. Checked:

  * positives (exclusive append, shared reader, const shared reader): both routes verified, Lean replay accepted,
    identical graphs, premises, guarantees and correspondence records; the receipt claims no allocation of the root;
  * concrete runs of the exclusive append on a direct record in stack, static, embedded and heap storage under
    AddressSanitizer and UndefinedBehaviorSanitizer (realloc succeeding and failing, injected): the invariants
    hold in memory, the root's storage is never touched by the allocator, nothing leaks;
  * the native normal-versus-rebased entry comparison (`crust-ir-fault`, CRUST_REBASE_ROOT/CRUST_REBASE_NORMALIZE)
    on every verified graph: canonical accepted, rebased with the raw exit refused, rebased with the normalized exit
    accepted (as the Lean witnesses);
  * negatives, each refused by both routes with the same reason: first_member with direct, a consumed direct record,
    out-of-scope clauses, another record type, a container-of cast, an escaping receiver, const as exclusive, const
    cast away, a write through a shared receiver, root release, child release by member, the embedded contract on a
    direct body, the direct contract on an embedded body, a misidentified owned child, raw (pre-normalized) rows
    bypassing the normalizer;
  * graph and contract corruptions refused by both independent correspondence checkers with identical traces:
    operations outside the covered subset, an out-of-scope clause on a genuine graph.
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
INCLUDES = [here / "include", shared / "include", resize_here / "include", root / "tests/contracts/consumed_records/include",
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
DIRECT = dict(designation="direct", container="DirectBuf", alignment=8, descriptor="alloc", owned="data",
              nullable=False, extent="cap")


def append_row(name="dr_append", permission="exclusive", entry=None, inputs=True):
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


NOT_DIRECT = "direct receiver is not a pointer to the container record"
CASES = {
    # label: (fixture, row, expected status, reason fragment)
    "exclusive direct append (the buf_on_data body on a directly passed record)":
        ("dr_append", append_row(), "verified", None),
    "shared direct reader": ("dr_check", reader_row("dr_check"), "verified", None),
    "const direct receiver, shared (DC2)": ("dr_const_check", reader_row("dr_const_check"), "verified", None),
    "const direct receiver with an exclusive loan": (
        "dr_const_check", reader_row("dr_const_check", permission="exclusive"), "unsupported",
        "a const direct receiver admits only a shared loan"),
    "direct with first_member present": (
        "dr_append", append_row(entry={"first_member": "alloc"}), "unsupported", "unsupported direct-record clause"),
    "a consumed direct record (owned + consume)": (
        "dr_check", dict(reader_row("dr_check"), permissions=[{"parameter": 0, "permission": "owned"}],
                         effects=[{"consume": 0}]), "unsupported", "a direct record is a borrowed receiver only"),
    "direct with an interface clause": (
        "dr_check", reader_row("dr_check", entry={"interface": {"slots": {"feed": 0}}}), "unsupported",
        "unsupported direct-record clause"),
    "direct with an access path": (
        "dr_check", reader_row("dr_check", entry={"path": {"steps": [{"member": "aux"}]}}), "unsupported",
        "unsupported direct-record clause"),
    "the formal designates another record type": ("dr_other", reader_row("dr_other"), "unsupported", NOT_DIRECT),
    "the receiver cast to another record (container-of)": ("dr_cast", reader_row("dr_cast"), "unsupported", None),
    "the receiver stored (escapes)": ("dr_escape", reader_row("dr_escape"), "unsupported", None),
    "const cast away, then written": ("dr_cast_const", reader_row("dr_cast_const"), "unsupported", None),
    "a write through a shared direct receiver": (
        "dr_append", append_row(permission="shared"), "unsupported", None),
    "the lent record released (root release)": (
        "dr_release_root", dict(reader_row("dr_release_root", permission="exclusive"), result={"void": True}),
        "unsupported", None),
    "a nullable child released by member (outside the subset)": (
        "dr_release_child", dict(reader_row("dr_release_child", permission="exclusive", entry={"nullable": True}),
                                 result={"void": True}), "unsupported", None),
    "the embedded contract on a direct body": (
        "dr_append", append_row(entry={"designation": None, "first_member": "alloc"}), "unsupported", None),
    "the direct contract on an embedded body": (
        "bc_keel_append", append_row("bc_keel_append", entry={"container": "LimitBuf"}), "unsupported", None),
    "a misidentified owned child (aux for data)": (
        "dr_append", append_row(entry={"owned": "aux"}), "unsupported", None),
    "a raw borrowed row with designation and a path (bypassing the normalizer)": (
        "dr_check", raw(reader_row("dr_check"), path={"steps": [{"member": "aux"}]}), "unsupported", None),
    "a raw consumed row with designation (bypassing the normalizer)": (
        "dr_check", dict(raw(reader_row("dr_check")), effect="consumed_record"), "unsupported", None),
}
FIXTURE_DIR = {"bc_keel_append": root / "tests/contracts/byte_copy/fixtures"}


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
    "stack": "DirectBuf local; DirectBuf *b = &local;",
    "static": "static DirectBuf object; DirectBuf *b = &object;",
    "embedded": "static Holder holder; DirectBuf *b = &holder.inner;",
    "heap": "DirectBuf *b = malloc(sizeof(DirectBuf));",
}


def execute(work, storage):
    """Concrete runs of dr_append on a direct record in the given storage (len 5, cap 32, max_size 0 and 64, a live
    32-byte child of 7s), realloc succeeding and failing (injected). On a nonzero result the record is the entry's;
    on 0, len <= cap and the first len bytes are the entry's 7s then the copied 9s. The record's own storage is never
    passed to the allocator (the pool checks every release); nothing leaks."""
    folder = Path(tempfile.mkdtemp(dir=work))
    (folder / "main.c").write_text(
        '#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include "direct.h"\n'
        '#include "pool_resize.h"\nint dr_append(DirectBuf *, const char *, size_t);\nint ti_outstanding(void);\n'
        "void ti_fail_acquisition(int);\n"
        "int main(int argc, char **argv) {\n  size_t max = strtoull(argv[1], 0, 10);\n"
        "  size_t len = strtoull(argv[2], 0, 10); int fail = atoi(argv[3]);\n"
        "  size_t have = len <= 4096 ? len : 1;\n  char *source = malloc(have ? have : 1);\n"
        "  memset(source, 9, have ? have : 1);\n  PoolAllocator pool = {1};\n"
        f"  {STORAGE[storage]}\n"
        "  b->alloc = &pool; b->len = 5; b->cap = 32; b->max_size = max; b->aux = 0;\n"
        "  b->data = pool_alloc(&pool, 32);\n  memset(b->data, 7, 32);\n  DirectBuf before;\n"
        "  memcpy(&before, b, sizeof before);\n  if (fail) ti_fail_acquisition(0);\n"
        "  int r = dr_append(b, source, len);\n  ti_fail_acquisition(-1);\n"
        "  if (r != 0 && memcmp(&before, b, sizeof before)) return 101;\n"
        "  if (r == 0 && b->len > b->cap) return 102;\n"
        "  if (r == 0 && b->max_size > 0 && b->len > b->max_size) return 103;\n"
        "  for (size_t i = 0; r == 0 && i < b->len; ++i)\n"
        "    if (b->data[i] != (i >= 5 && i < 5 + len ? 9 : 7)) return 105;\n"
        "  if (b->alloc != &pool) return 104;\n  pool_free(b->alloc, b->data, b->cap);\n"
        + ("  free(b);\n" if storage == "heap" else "") +
        '  free(source);\n  printf("%d %d\\n", r, ti_outstanding());\n  return 0;\n}\n')
    binary = folder / storage
    sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    common = ["-std=c11", "-g", "-O0", "-Wno-unused-variable", *[f"-I{i}" for i in INCLUDES]]
    steps = [[opts.clang, *common, *sanitize, "-fsanitize=unsigned-integer-overflow", "-c", source_of("dr_append"),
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


APPEND = "exclusive direct append (the buf_on_data body on a directly passed record)"
READER = "shared direct reader"
# label: (case, graph edit, contract edit, expected refusal fragment)
MUTATIONS = [
    ("a path-only header in a direct graph (entry_root_nullable)", READER,
     lambda g: g.replace("receiver shared\n", "receiver shared\nentry_root_nullable\n"), None,
     "operation outside the direct-record subset: entry_root_nullable"),
    ("a release instruction in a direct graph", APPEND,
     lambda g: re.sub(r"(block 0\n)", r"\1  release_sized 3 0 0 0 0 0 @1\n", g, count=1), None,
     "operation outside the direct-record subset: release_sized"),
    ("an interface clause on a genuine direct graph (contract corruption)", READER, None,
     {"interface": {"slots": {"feed": 0}}}, "unsupported direct-record contract"),
]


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
            r["no_root_allocation_claimed"] = receipt_claims_no_root_allocation(p)
            r["rebased"] = rebased((n.get("lowering") or {}).get("kernel_ir") or (p.get("lowering") or {}).get("ir", ""))
            ok = (p.get("status") == "verified_with_trust" and lean == "accepted" and
                  n.get("status") == "native_verified" and r["identical"] and r["no_root_allocation_claimed"] and
                  r["rebased"] == {"canonical": "accepted", "rebased_raw": "CR006", "rebased_normalized": "accepted"})
            if fixture == "dr_append":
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
    for label, case, graph_edit, entry_change, reason in MUTATIONS:
        fixture, row, _, _ = CASES[case]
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
        py = python_trace(fixture, row["function"], rows, graph, own)
        na = native_trace(work, fixture, row["function"], rows_path, graph)
        same = all(py.get(k) == na.get(k) for k in ("needs", "refused", "result", "binding", "paths"))
        ok = bool(py.get("refused")) and reason in str(py.get("refused")) and same
        report["mutations"][label] = {"python": py.get("refused"), "native": na.get("refused"),
                                      "identical_traces": same}
        print(f"{'ok  ' if ok else 'FAIL'} {label}: correspondence {py.get('refused')!r} (traces identical: {same})")
        if not ok:
            failures.append("mutation " + label)

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else
          f"All {len(CASES)} direct-record cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
