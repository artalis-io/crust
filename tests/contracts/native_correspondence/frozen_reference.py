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

Historical compatibility is compared only within the vocabulary the reference
supports: its seeded mutations draw from the decoder keywords frozen at the
reference revision (reference/keywords.txt), and a graph using a directive the
reference does not know is excluded from the comparison and reported. Separately,
seeded mutations over the complete current vocabulary require the traced and
untraced current checker to agree, and report every graph the native reader
rejects as malformed but the checker alone accepts (the reader runs first in every
route, so such a graph is refused there); `resize_child 4` (a terminator without
its operands) is a permanent malformed-input control the checker itself must reject.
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
cli.add_argument("--kernel", required=True, type=Path)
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
# The reference decoder's keywords, frozen at the reference revision (generic.keywords applied to
# formal/lean/ResourceCFG.lean at REFERENCE_REVISION), and the complete current vocabulary.
KEYWORDS_SHA256 = "51a9008000f5b0db0d0d324b1b5cc794076b236e02a6e8a4989bb2ebcdeaf342"
frozen_words = Path(__file__).resolve().parent / "reference/keywords.txt"
if hashlib.sha256(frozen_words.read_bytes()).hexdigest() != KEYWORDS_SHA256:
    raise SystemExit("the frozen reference vocabulary differs from its recorded revision")
words = frozen_words.read_text().split()
current_words = generic.keywords((ROOT / "formal/lean/ResourceCFG.lean").read_text())
assert set(words) <= set(current_words), "the current decoder dropped a reference keyword"
rng = random.Random(opts.seed)
current_rng = random.Random(opts.seed + 1)
mutation_table = {}
for suite, fixture, description, replacements in cases.mutations():
    mutation_table.setdefault((suite, fixture), []).append(replacements)


def outcome(function, *args, **kwargs):
    try:
        return ["result", json.loads(json.dumps(function(*args, **kwargs)))]
    except Exception as error:
        return ["raised", type(error).__name__, str(error)]


import subprocess  # noqa: E402


LATER = set(current_words) - set(words)  # directives introduced after the reference revision


def later_directives(graph):
    """The directives of the graph that the reference decoder does not know but the current one does."""
    return sorted({(line.split() or [""])[0] for line in graph.split("\n")} & LATER)


def malformed(graph):
    run = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=60)
    return run.returncode != 0 and "malformed or oversized textual IR" in run.stderr


compared, failures, excluded, current_checked, malformed_rejected, malformed_accepted = 0, [], [], 0, 0, []
PERMANENT = ("exported_records no declared alignment guarantee", "  edges 4", "  resize_child 4")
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
        current_graphs = [generic.mutate(ir, current_rng, current_words)[0] for _ in range(opts.graph_mutations)]
        if case.label == PERMANENT[0]:
            assert PERMANENT[1] in ir, "the permanent malformed-input control's case changed"
            current_graphs.append(ir.replace(PERMANENT[1], PERMANENT[2], 1))
        kwargs = dict(sizes=lambda t: tx.type_sizes(case.source, [t])[t],
                      records=cache(lambda tag, descriptors=(): record_layout(tx, case.source, ast, tag, descriptors)),
                      containers=lambda record, name, descriptors, owned, ast_=None:
                          container_layout(tx, case.source, record, name, descriptors, owned, ast_))
        for graph in current_graphs:
            args = (ast, case.source, case.source.read_bytes(), case.function, graph, normalized, tx.files[str(case.source)])
            b = outcome(current.check, *args, **kwargs)
            c = outcome(current.check, *args, **kwargs, trace={})
            current_checked += 1
            bad = malformed(graph)
            if case.label == PERMANENT[0] and PERMANENT[2] in graph.split("\n"):
                assert bad and b[0] == "raised", ("the permanent malformed-input control was not rejected", b)
            if b != c:
                failures.append({"case": case.label, "current_vocabulary": True, "untraced": b, "traced": c})
                print(f"FAIL {case.label} (current vocabulary): {json.dumps([b, c])[:400]}")
            if bad and b[0] == "raised":
                malformed_rejected += 1
            elif bad:
                malformed_accepted.append(case.label)
        for graph in graphs:
            if later_directives(graph):
                excluded.append({"case": case.label, "directives": later_directives(graph)})
                continue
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
for x in excluded:
    print(f"excluded from the historical comparison: {x['case']}: directives {x['directives']}")
for label in malformed_accepted:
    print(f"reader-malformed, accepted by the checker alone (refused by the reader in every route): {label}")
print(json.dumps({"reference": REFERENCE_REVISION, "comparisons": compared, "excluded": len(excluded),
                  "current_vocabulary_checks": current_checked, "malformed_rejected": malformed_rejected,
                  "malformed_accepted_by_checker_alone": len(malformed_accepted),
                  "differences": len(failures)}))
if failures:
    raise SystemExit("the reporting-only trace changed a decision")
print("the traced checker decides exactly as the frozen reference")
