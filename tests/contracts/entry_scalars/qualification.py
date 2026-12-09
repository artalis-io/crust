"""Symbolic scalar entry values (M2b, source level).

A record provider's contract may declare size_t members with symbolic entry values
(`entry.scalars`) and relations between those values (`entry.relations`). A size_t
local initialized from such a member denotes its entry symbol (`load_value`, a claim
both engines check); a member store from such a local stores the symbol
(`store_value`); a literal store rebinds the member. Synthetic fixtures over a
bounded-buffer container (include/limited.h) and the D3a `pool` interface; nothing
here is production evidence. For each case:

  * both routes (Python/Lean reference and native) with the same status and refusal;
    for a verified case, identical graphs, premises, guarantees and correspondence
    records, Lean replay accepted, and a native AddressSanitizer run checking what
    the caller observes;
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
INCLUDES = [here / "include", root / "tests/contracts/consumed_records/include", shared / "include"]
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


def row(name, permission="shared", entry=ENTRY, result="void"):
    return {"function": name, "linkage": "external", "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": permission}],
            "effects": [{"consume": 0}] if permission == "owned" else [], "result": {result: True}, "entry": entry}


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}


# label: (fixture, contract row, expected status, reason fragment)
CASES = {
    "scalars and relations declared, receiver discarded": ("es_complete", row("es_complete"), "verified", None),
    "every entry value read": ("es_read", row("es_read"), "verified", None),
    "cap's value stored into max_size": ("es_copy", row("es_copy", "exclusive"), "verified", None),
    "len rebound by a literal": ("es_reset", row("es_reset", "exclusive"), "verified", None),
    "a load after a write (no entry value survives a store)": (
        "es_stale_load", row("es_stale_load", "exclusive"), "rejected", "CR008"),
    "cap rebound while the child is live": ("es_cap_store", row("es_cap_store", "exclusive"), "rejected", "CR008"),
    "shared: a value store": ("es_copy", row("es_copy"), "unsupported",
                              "operation outside a shared receiver's permission"),
    "a load of an undeclared member": (
        "es_undeclared_load", row("es_undeclared_load", entry=dict(ENTRY, scalars=["len", "cap"],
                                                                   relations=[{"le": ["len", "cap"]}])),
        "unsupported", "unsupported size_t local initializer"),
    # Admitted since M2c: a comparison of entry values adds path facts on each outcome.
    "a comparison of entry values (admitted since M2c)": ("es_compare", row("es_compare", result="scalar"),
                                                          "verified", None),
    # The contract against the declaration.
    "a 32-bit member declared an entry scalar": (
        "es_complete", row("es_complete", entry=dict(without(ENTRY, "relations"), scalars=["len", "small"])),
        "unsupported", "entry scalar member differs from its contract"),
    "a signed member declared an entry scalar": (
        "es_complete", row("es_complete", entry=dict(without(ENTRY, "relations"), scalars=["signed_len"])),
        "unsupported", "entry scalar member differs from its contract"),
    "a missing member declared an entry scalar": (
        "es_complete", row("es_complete", entry=dict(without(ENTRY, "relations"), scalars=["nope"])),
        "unsupported", "entry scalar member differs from its contract"),
    # Contract-form refusals.
    "the owned member declared an entry scalar": (
        "es_complete", row("es_complete", entry=dict(without(ENTRY, "relations"), scalars=["data"])),
        "unsupported", "unsupported borrowed-receiver entry contract"),
    "a relation naming an undeclared member": (
        "es_complete", row("es_complete", entry=dict(ENTRY, relations=[{"le": ["len", "small"]}])),
        "unsupported", "unsupported borrowed-receiver entry contract"),
    "a relation of a member with itself": (
        "es_complete", row("es_complete", entry=dict(ENTRY, relations=[{"le": ["len", "len"]}])),
        "unsupported", "unsupported borrowed-receiver entry contract"),
    "a repeated relation": (
        "es_complete", row("es_complete", entry=dict(ENTRY, relations=[RELATIONS[0], RELATIONS[0]])),
        "unsupported", "unsupported borrowed-receiver entry contract"),
    "relations without scalars": (
        "es_complete", row("es_complete", entry=without(ENTRY, "scalars")),
        "unsupported", "unsupported borrowed-receiver entry contract"),
    "a relation of another form": (
        "es_complete", row("es_complete", entry=dict(ENTRY, relations=[{"lt": ["len", "cap"]}])),
        "unsupported", "unsupported borrowed-receiver entry contract"),
}

# (label, verified case, graph replacements, contract changes): consistent for both engines, wrong for
# the source or the contract.
MUTATIONS = [
    ("a declared relation dropped from the graph", "every entry value read",
     [("entry_relation le_if_positive 4 2 4\n", "")], None),
    ("a different member loaded in the graph", "every entry value read",
     [("load_value 8 0 2 256 7 4", "load_value 8 0 3 320 7 5")], None),
    ("a different member stored in the graph", "cap's value stored into max_size",
     [("store_value 1 0 4 384", "store_value 1 0 2 256")], None),
    ("an entry scalar and its load dropped from the graph", "every entry value read",
     [("entry_scalar 4 6\n", ""), ("entry_relation le_if_positive 4 2 4\n", ""),
      ("  shared 1 12 @9\n  load_value 12 0 4 384 11 6 @9\n  end 12 @9\n", "")], None),
    ("max_size undeclared in the contract and the graph, its load dropped", "every entry value read",
     [("entry_scalar 4 6\n", ""), ("entry_relation le_if_positive 4 2 4\n", ""),
      ("  shared 1 12 @9\n  load_value 12 0 4 384 11 6 @9\n  end 12 @9\n", "")],
     dict(entry=dict(ENTRY, scalars=["len", "cap"], relations=[RELATIONS[0]]))),
]


def args():
    return sum((["-I", str(i)] for i in INCLUDES), [])


def contracts(work, label, contract):
    rows = json.loads(json.dumps(interfaces["pool"])) + [contract]
    # Distinct labels get distinct files (a truncated label could collide with its " source" twin).
    path = Path(work) / (__import__("hashlib").sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def reference(path, name, fixture):
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (fixture + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, *args()], capture_output=True, text=True,
                         timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native_route(path, name, source):
    run = subprocess.run([opts.crust, "verify", "--function", name, "--contracts", path, *args(), source],
                         capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def first_diagnostic(text):
    return next((line.split("error: ", 1)[1] for line in (text or "").splitlines() if "error: " in line),
                (text or "").strip())


def execute(work, fixture, contract):
    """Native corroboration (child live, and null): the record and child stay releasable, the descriptor
    and the extent unchanged; for a shared receiver every byte unchanged."""
    folder = Path(tempfile.mkdtemp(dir=work))
    shared_mode = contract["permissions"][0]["permission"] == "shared"
    (folder / "main.c").write_text(
        '#include <stdio.h>\n#include <string.h>\n#include "limited.h"\n' +
        f"void {fixture}(struct vbase *);\nint ti_outstanding(void);\n"
        "static int run(int live) {\n  PoolAllocator pool = {1};\n  LimitBuf *b = pool_alloc(&pool, sizeof(LimitBuf));\n"
        "  b->alloc = &pool; b->len = 5; b->cap = 32; b->max_size = 64; b->small = 1; b->signed_len = 2;\n"
        "  b->data = live ? pool_alloc(&pool, 32) : NULL;\n  LimitBuf before;\n  memcpy(&before, b, sizeof before);\n"
        f"  {fixture}(&b->base);\n  if (b->alloc != before.alloc) return 100;\n" +
        ("  if (memcmp(&before, b, sizeof before)) return 101;\n" if shared_mode else "") +
        "  if (b->data && (b->data != before.data || b->cap != before.cap)) return 102;\n"
        "  if (b->data) pool_free(b->alloc, b->data, b->cap);\n  pool_free(&pool, b, sizeof(LimitBuf));\n"
        "  return ti_outstanding();\n}\n"
        'int main(void) {\n  int r = run(1) + run(0);\n  printf("%d\\n", r);\n  return 0;\n}\n')
    binary = folder / fixture
    built = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", "-Wno-unused-variable", *[f"-I{i}" for i in INCLUDES],
                            folder / "main.c", here / "fixtures" / (fixture + ".c"), shared / "src/allocators.c",
                            "-o", binary], capture_output=True, text=True)
    if built.returncode:
        return "uncompilable: " + built.stderr[-200:]
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60)
    if "ERROR: AddressSanitizer" in run.stderr or "runtime error" in run.stderr:
        return "sanitizer"
    if "release mismatch" in run.stderr:
        return "release mismatch"
    if run.returncode:
        return f"failed {run.returncode}"
    return {"caller_observation": "intact", "entry_states": 2} if int(run.stdout.split()[0]) == 0 else "observed"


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
        p = reference(path, contract["function"], fixture)
        n = native_route(path, contract["function"], here / "fixtures" / (fixture + ".c"))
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
                  r["execution"] == {"caller_observation": "intact", "entry_states": 2})
            (opts.results / f"{fixture}.{contract['permissions'][0]['permission']}.receipt.json").write_text(
                json.dumps(p, indent=2, sort_keys=True) + "\n")
        else:
            ok = (p.get("status") == n.get("status") == expected and (reason or "") in r["reason"] and
                  r["reason"] == r["native_reason"])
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
          f"All {len(CASES)} entry-scalar cases and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
