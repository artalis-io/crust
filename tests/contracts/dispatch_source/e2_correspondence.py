#!/usr/bin/env python3
"""E2 independent correspondence: every omitted member write is covered by both correspondence checkers.

A declared member write emits no operation in the resource graph, so a checker that missed a write would accept
the graph of the declared function paired with a source that writes more, or writes differently. This check gives
both independent checkers the accepted graph of the synthetic E2 caller (`fixtures/member_write.c`, lowered by the
native route under its contract) together with source variants that keep every line number unchanged
(`fixtures/e2_correspondence/`). Each checker runs on its own:
- the native checker (`crust correspond`) parses the source separately and never lowers it;
- the Python checker (`allocator_correspondence.check`) runs on the AST of an admission pass that does not lower
  the function (no function contracts are given to the plugin).
Neither relies on the lowering's refusal.

Expected outcomes:
- 2 accepted: the original source, and a second declared write of the same member (`duplicate_write`);
- 12 refused, each by both checkers with the recorded reason. The variants are: an undeclared member, a write
  through a pointer, a write through an alias, a write nested in a condition, a write nested in a value, the path
  member written, a non-literal value, a compound assignment, an increment, a comma expression, a write inside a
  dispatch argument, and an undeclared write after the dispatch.

The two checkers' traces must be identical in every case.

Registered as `platform/e2-correspondence`. The cases are the E2 closure review's probe (2026-12-15), archived in
`ci/evidence/l3-completion-2026-12-15/closure/`. Synthetic; not production evidence.
"""
import argparse
import hashlib
import json
import subprocess
import sys
from functools import cache
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--crust", required=True)
parser.add_argument("--system", required=True)
parser.add_argument("--clang", required=True)
parser.add_argument("--audit", required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
opts = parser.parse_args()

here = Path(__file__).resolve().parent
root = here.parents[2]
T = root / "tests/contracts"
FIX = here / "fixtures"
VARIANTS = FIX / "e2_correspondence"
INCLUDES = [T / "entry_scalars/include", T / "consumed_records/include", T / "typed_instances/include",
            T / "receiver_resize/include", here / "include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402
from function_effects import normalize  # noqa: E402
from dispatch_binding import in_unit_of  # noqa: E402

opts.work.mkdir(parents=True, exist_ok=True)
opts.results.mkdir(parents=True, exist_ok=True)

ACCEPTED = {"member_write", "duplicate_write"}
REFUSED = {
    "comma": "unsupported assignment",
    "compound": "access path used other than by its admitted reads",
    "increment": "access path used other than by its admitted reads",
    "nested_in_condition": "expected direct binding",
    "nested_in_value": "unsupported member write value",
    "nonliteral_value": "access path used other than by its admitted reads",
    "other_object_write": "access path used other than by its admitted reads",
    "path_member_write": "access path used other than by its admitted reads",
    "pointer_write": "access path used other than by its admitted reads",
    "undeclared_after_dispatch": "access path used other than by its admitted reads",
    "undeclared_member": "access path used other than by its admitted reads",
    "write_in_dispatch_arg": "unsupported scalar comparison operand",
}

# The contracts of dispatch_source/qualification.py: the pool and resize interfaces, the provider feed_impl
# (unit A), and the E2 caller conn_feed with its embedded path, two declared writes and one value formal.
pool = json.loads((T / "typed_instances/interfaces.json").read_text())["pool"]
R = json.loads((T / "receiver_resize/interfaces.json").read_text())["pool_realloc"]
R5 = dict(R, parameter=dict(R["parameter"], preserves="prefix"))
REL = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
SOURCE = {"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": True, "unshared": True}
SLOTS = {"feed": 0, "destroy": 1}
ZERO = "0" * 64
WPATH = {"steps": [{"member": "reader", "within": ["req"]}], "nullable": True}
WACC = [{"level": 0, "member": "cut", "access": "write"}, {"level": 0, "member": "status", "access": "write"}]


def row(name, linkage, iface):
    return {"function": name, "linkage": linkage, "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": "exclusive"}], "effects": [], "result": {"scalar": True},
            "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                          nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                          exit_relations=REL, initialized="len", interface=iface),
            "inputs": [SOURCE, {"parameter": 2, "kind": "size"}]}


def contracts(label, pins):
    caller = row("conn_feed", "external", {"slots": SLOTS, "providers": pins, "factory": "reader_create"})
    caller["entry"].update(path=WPATH, accesses=WACC, values=[3])
    rows = pool + [R5, row("feed_impl", "internal", {"slots": SLOTS}), caller]
    path = opts.work / ("contracts-" + hashlib.sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", opts.system]


def native(function, source, path, providers=()):
    run = subprocess.run([opts.crust, "verify", "--function", function, "--contracts", str(path), *config(),
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def python_trace(graph, source, rows):
    """The Python checker alone: the admission plugin audits the unit but is given no function contracts, so it
    does not lower the function."""
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [opts.system], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(source, opts.audit, ["conn_feed"], function_contracts=None,
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), "conn_feed", graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a),
                  offsets=lambda t, paths: tx.member_offsets(source, t, paths), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def native_trace(graph, source, contract_path):
    """The native checker alone (`crust correspond`: a separate parse, no lowering)."""
    path = opts.work / ("graph-" + hashlib.sha256(graph.encode()).hexdigest()[:16] + ".ir")
    path.write_text(graph)
    run = subprocess.run([opts.crust, "correspond", "--function", "conn_feed", "--contracts", str(contract_path),
                          "--graph", str(path), *config(), str(source)], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


failures = []

# The provider's qualified evidence in its own unit, then the E2 caller's accepted graph.
A = FIX / "a/reader.c"
own = native("feed_impl", A, contracts("provider", [dict(id=0, function="feed_impl", linkage="internal",
                                                            source_sha256=ZERO, graph_sha256=ZERO,
                                                            contract_sha256=ZERO)]))
pin = dict(id=0, function="feed_impl", linkage="internal", source_sha256=own.get("source_sha256") or ZERO,
           graph_sha256=own.get("graph_sha256") or ZERO, contract_sha256=own.get("effective_contracts_sha256") or ZERO)
contract_path = contracts("E2 correspondence", [pin])
accepted = native("conn_feed", FIX / "member_write.c", contract_path, ["0=%s" % A])
graph = (accepted.get("lowering") or {}).get("ir", "")
if accepted.get("status") != "native_verified" or not graph:
    print("FAIL the E2 caller is not verified: %s" % accepted.get("reason"))
    sys.exit(1)
rows = in_unit_of([normalize(r) for r in json.loads(contract_path.read_text())], "conn_feed")
lines = (FIX / "member_write.c").read_text().count("\n")

cases = [("member_write", FIX / "member_write.c")] + [(p.stem, p) for p in sorted(VARIANTS.glob("*.c"))]
if {name for name, _ in cases} != ACCEPTED | set(REFUSED):
    failures.append("the variant set differs from the registered one")
records = []
for name, source in cases:
    py, na = python_trace(graph, source, rows), native_trace(graph, source, contract_path)
    problems = []
    if source.read_text().count("\n") != lines:
        problems.append("line count differs from member_write.c")
    if py != na:
        problems.append("traces differ")
    expected = None if name in ACCEPTED else REFUSED.get(name)
    for checker, trace in (("python", py), ("native", na)):
        if not trace.get("needs"):
            problems.append("%s checker did not run" % checker)
        if trace.get("refused") != expected:
            problems.append("%s: %r, expected %r" % (checker, trace.get("refused"), expected))
    print(("FAIL " if problems else "ok   ") + "%-26s %s%s" % (
        name, "accepted" if expected is None else "refused: " + expected, " -- " + "; ".join(problems) if problems else ""))
    records.append({"case": name, "expected": expected, "python": py.get("refused"), "native": na.get("refused"),
                    "identical": py == na, "checks": len(py.get("needs", []))})
    failures += problems
(opts.results / "e2-correspondence.json").write_text(json.dumps(records, indent=1, sort_keys=True))
good = sum(1 for r in records if r["identical"] and r["python"] == r["expected"] == r["native"])
print("%d/%d E2 correspondence cases (both checkers independent, identical traces)" % (good, len(records)))
sys.exit(1 if failures else 0)
