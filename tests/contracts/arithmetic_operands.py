"""Inject integer-type, operand and extent changes while retaining the original C TU."""
import argparse
from copy import deepcopy
from pathlib import Path
import tempfile
from unittest.mock import patch
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/admission"))
sys.path.insert(0, str(ROOT / "src/contracts"))
from translation import Translation, validate_operands, validate_scalar_types
from check import check
from lower import Lower

parser = argparse.ArgumentParser()
for name in ("clang", "audit", "kernel"):
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
with tempfile.TemporaryDirectory() as work:
    src = Path(work) / "arithmetic.c"
    src.write_text("""unsigned long f(unsigned long a, int b) {
        if ((unsigned int)b < a) return (unsigned long)(unsigned short)(a + 9UL);
        return (unsigned long)(b + 3);
    }""")
    tx = Translation(args.clang, [src], [], [], [])
    try:
        with patch("translation.validate_scalar_types", wraps=validate_scalar_types) as types, \
             patch("translation.validate_operands", wraps=validate_operands) as operands:
            ast, _ = tx.parse(src,args.audit,["f"],resource_operands=True)
        _, native, profile = types.call_args.args
        events = operands.call_args.args[1]
        def find(tree, pred):
            pending = [tree]
            while pending:
                node = pending.pop()
                if pred(node):
                    return node
                pending.extend(node.get("inner", []))
            raise AssertionError("fault site absent")
        edits = [("CStyleCastExpr", "unsigned short", "unsigned int"),
                 ("IntegerLiteral", "unsigned long", "unsigned long long"),
                 ("ImplicitCastExpr", "int", "unsigned int"),
                 ("BinaryOperator", "unsigned long", "long")]
        for kind, original, changed in edits:
            damaged = deepcopy(ast)
            node = find(damaged,lambda n: n["kind"] == kind and n["type"]["qualType"] == original)
            node["type"]["qualType"] = changed
            try:
                validate_scalar_types(damaged, native, profile)
            except ValueError:
                continue
            raise AssertionError((kind, changed))
        for operation, change in [("<", "swap"), ("+", "-")]:
            damaged = deepcopy(ast)
            node = find(damaged,lambda n: n.get("opcode") == operation)
            if change == "swap":
                node["inner"].reverse()
            else:
                node["opcode"] = change
            try:
                validate_operands(damaged, events)
            except ValueError:
                continue
            raise AssertionError((operation, change))
    finally:
        tx.close()

fixture = ROOT / "tests/contracts/initialized"
args.source, args.client, args.contracts = [fixture/name for name in ("provider.c", "client.c", "effects.json")]
args.include = args.system = []
args.lean = args.dump_dir = None
original = Lower.lower
def corrupt(self):
    graph = original(self)
    tokens = {w[3] for line in graph.splitlines() if (w := line.split())[0] == "try_alloc_sized"}
    changed = []
    for line in graph.splitlines():
        words = line.split()
        if words[0] == "extent_literal" and words[1] in tokens:
            line = f"extent_literal {words[1]} {int(words[2])+1}"
        changed.append(line)
    return "\n".join(changed) + "\n"
with patch.object(Lower, "lower", corrupt):
    try:
        check(args)
    except ValueError as exc:
        assert "extent token differs from native integer value" in str(exc), exc
    else:
        raise AssertionError("invented scaled allocation size accepted")
print("Four intermediate-type faults, two operator/operand faults and a changed extent rejected")

# A one-way scalar branch must retain its arithmetic justification even if a
# producer omits both the proof and its own record of that proof obligation.
from correspondence import check_pruned_edges
graph = "block 0\nedges 1\nblock 1\nreturn\nblock 2\nreturn\n"
branch = dict(checked="affine_branch_feasibility", function="f", source_offset=10,
              block=0, true_block=1, false_block=2, true_reachable=True, false_reachable=False)
proof = dict(obligation="infeasible_successor", function="f", source_offset=10, block=2)
assert check_pruned_edges(graph, [branch], [proof]) == 1
for branches, proofs in (([], []), ([branch], []), ([branch], [dict(proof, block=1)]),
                         ([dict(branch, true_block=2)], [proof]), ([branch], [dict(proof, source_offset=9)])):
    try:
        check_pruned_edges(graph, branches, proofs)
    except ValueError:
        continue
    raise AssertionError("omitted or misbound pruned-edge evidence accepted")
print("Five incomplete or misbound scalar edge proofs rejected")

for displaced in (0, 7):
    try:
        # Even consistent changes to the proof and producer's side table must
        # not discharge an obligation at entry or a nonexistent block.
        check_pruned_edges(graph, [dict(branch, false_block=displaced)], [dict(proof, block=displaced)])
    except ValueError:
        continue
    raise AssertionError("proof accepted for a fabricated excluded successor")
