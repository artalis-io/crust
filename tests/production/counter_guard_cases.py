"""Challenge native-size addition proofs at both real PART_DATA return sites."""
from copy import deepcopy
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "src/production"))
from event_results import check_results
from translation import Translation
from verify import body, kids, walk

clang, plugin, checkout, *systems = sys.argv[1:]
keel = Path(checkout).resolve()
source = keel / "src/protocols/http/http_body_reader_multipart.c"
spec = json.loads((root / "src/production/keel-slice-export.json").read_text())
helpers = json.loads((root / "src/production/keel-errors.json").read_text())["functions"]
tx = Translation(clang, [source], [keel/"include", keel/"src"], [keel/"src"], systems)
try:
    ast, _ = tx.parse(source, plugin, [spec["function"], *helpers], literal_array_bounds=True)
finally:
    tx.close()
claim = check_results(ast, spec, helpers)["counter_arithmetic"]
assert claim["guarded_counts"] == ["body_len","safe"] and "SIZE_MAX - used" in claim["zero_limit_residual"]

for count in claim["guarded_counts"]:
    for mutation in ("bypass first comparison", "wrong remaining capacity", "wrong used place",
                     "reversed subtraction", "signed computation", "narrow limit", "foreign alias"):
        tree = deepcopy(ast)
        fn, = [f for f in kids(tree) if f.get("name") == spec["function"] and body(f)]
        for block in walk(body(fn)):
            if block.get("kind") != "CompoundStmt":
                continue
            found = False
            for i, update in enumerate(kids(block)):
                if (update.get("kind") != "CompoundAssignOperator" or
                        not any(n.get("referencedDecl",{}).get("name") == count for n in walk(update))):
                    continue
                test = kids(kids(block)[i-1])[0]
                checks = next(n for n in walk(test) if n.get("opcode") == "||")
                first, second = kids(checks)
                sub = kids(second)[1]
                if mutation == "bypass first comparison": checks["opcode"] = "&&"
                elif mutation == "wrong remaining capacity": sub["inner"][1] = deepcopy(kids(sub)[0])
                elif mutation == "wrong used place": second["inner"][0] = deepcopy(kids(first)[0])
                elif mutation == "reversed subtraction": sub["inner"].reverse()
                elif mutation == "signed computation": update["computeResultType"]["qualType"] = "int"
                elif mutation == "narrow limit": kids(sub)[0]["type"]["qualType"] = "unsigned char"
                else: sub["type"]["typeAliasDeclId"] = "a block-local size_t lookalike"
                found = True
                break
            if found: break
        else:
            raise AssertionError("missing counter site " + count)
        try:
            check_results(tree, spec, helpers)
        except ValueError as exc:
            assert "counter guard" in str(exc) or "counter update" in str(exc), (count, mutation, exc)
            continue
        raise AssertionError((count,mutation))
print("two production guards discharged on positive-limit paths; fourteen typed counter mutations rejected")
