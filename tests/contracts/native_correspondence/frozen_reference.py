"""The Python checker's reporting-only trace changes no decision (N3).

`allocator_correspondence.check` gained an optional `trace`. This control loads
the checker exactly as it was at a frozen reference revision, before the trace
existed, and runs three variants on every configured fixture, coordinated
corruption control and seeded graph mutation:

- the reference;
- the current checker without a trace;
- the current checker with a trace.

The returned correspondence object, or the raised exception's type and
message, must be identical for all three.
"""
import argparse
import importlib.util
import json
import random
import sys
import tempfile
from functools import cache
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit"):
    cli.add_argument("--" + flag, required=True, type=Path)
# The checker as committed at ea1a81294ae9c1124da1c76e7588e1f1df57550b, before the
# reporting-only trace, stored byte for byte (the qualification snapshot has no git).
REFERENCE_REVISION = "ea1a81294ae9c1124da1c76e7588e1f1df57550b"
REFERENCE_SHA256 = "6d2b49f32b23586e10765a3768b8ab53ef8c4a04c950ecd838b19a61f70c0b6e"
cli.add_argument("--graph-mutations", type=int, default=4)
cli.add_argument("--seed", type=int, default=20261207)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission"), str(ROOT / "tests/contracts/native_correspondence")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402
import allocator_correspondence as current  # noqa: E402
import cases  # noqa: E402

import hashlib  # noqa: E402

frozen = Path(__file__).resolve().parent / "reference/allocator_correspondence.py"
if hashlib.sha256(frozen.read_bytes()).hexdigest() != REFERENCE_SHA256:
    raise SystemExit("the frozen reference checker differs from its recorded revision")
spec = importlib.util.spec_from_file_location("allocator_correspondence_reference", frozen)
reference = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reference)
assert "trace" not in frozen.read_text(), "the reference revision already has the trace"
gspec = importlib.util.spec_from_file_location("decoder_differential", ROOT / "tests/formal/decoder_differential.py")
generic = importlib.util.module_from_spec(gspec)
gspec.loader.exec_module(generic)
words = generic.keywords((ROOT / "formal/lean/ResourceCFG.lean").read_text())
rng = random.Random(opts.seed)
mutation_table = {}
for suite, fixture, description, replacements in cases.mutations():
    mutation_table.setdefault((suite, fixture), []).append(replacements)


def outcome(function, *args, **kwargs):
    try:
        return ["result", json.loads(json.dumps(function(*args, **kwargs)))]
    except Exception as error:
        return ["raised", type(error).__name__, str(error)]


compared, failures = 0, []
for case in cases.cases():
    try:
        normalized = [normalize(r) for r in case.rows]
    except ValueError:  # the contract itself is refused: no correspondence runs
        continue
    tx = Translation(opts.clang, [case.source], [str(i) for i in case.includes], [], [], scoped_admission=True)
    try:
        try:
            ast, _ = tx.parse(case.source, opts.audit, [case.function], function_contracts=json.dumps(normalized).encode(),
                              literal_array_bounds=True, layout_operands=True, resource_operands=True)
        except Exception:
            continue
        ir = tx.lowered.get(case.function, {}).get("ir")
        if ir is None:
            continue
        graphs = [ir]
        if case.label == f"{case.suite} {case.function}":
            for replacements in mutation_table.get((case.suite, case.function), []):
                g = ir
                for old, new in replacements:
                    g = g.replace(old, new)
                graphs.append(g)
        graphs += [generic.mutate(ir, rng, words)[0] for _ in range(opts.graph_mutations)]
        kwargs = dict(sizes=lambda t: tx.type_sizes(case.source, [t])[t],
                      records=cache(lambda tag, descriptors=(): record_layout(tx, case.source, ast, tag, descriptors)),
                      containers=lambda record, name, descriptors, owned, ast_=None:
                          container_layout(tx, case.source, record, name, descriptors, owned, ast_))
        for graph in graphs:
            args = (ast, case.source, case.source.read_bytes(), case.function, graph, normalized, tx.files[str(case.source)])
            a = outcome(reference.check, *args, **kwargs)
            b = outcome(current.check, *args, **kwargs)
            c = outcome(current.check, *args, **kwargs, trace={})
            compared += 1
            if not (a == b == c):
                failures.append({"case": case.label, "reference": a, "untraced": b, "traced": c})
                print(f"FAIL {case.label}: {json.dumps([a, b, c])[:400]}")
    finally:
        tx.close()
print(json.dumps({"reference": REFERENCE_REVISION, "comparisons": compared, "differences": len(failures)}))
if failures:
    raise SystemExit("the reporting-only trace changed a decision")
print("the traced checker decides exactly as the frozen reference")
