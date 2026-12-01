"""Remove one path-specialized emitted operation at a time, keeping source and other copies intact."""
import argparse
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"src/contracts"))
from check import check, check_correspondence
from schema import Unsupported

parser = argparse.ArgumentParser(description=__doc__)
for name in ("clang","audit","kernel"):
    parser.add_argument("--"+name,type=Path,required=True)
parser.add_argument("--system",action="append",default=[])
args = parser.parse_args()
source = ROOT/"tests/g1/json-c-0.18"
args.source,args.client,args.contracts = source/"arraylist.c", ROOT/"tests/g2/client.c", ROOT/"tests/g2/contracts.json"
args.include,args.dump_dir,args.lean = [source],None,None
refused = []


def remove_one(graph, rows, ast, selected, effects, *metadata):
    baseline = check_correspondence(graph,rows,ast,selected,effects,*metadata)
    if not graph.splitlines()[1].startswith("aggregate_mut "):
        return baseline
    # Match the reachable control-flow mutation in scalar_graph_review.py.
    owner = next(r.split()[1] for r in graph.splitlines() if r.startswith("aggregate_mut "))
    assert baseline["typed_source_operands"]["mandatory_source_call_arms"] == 4, baseline
    for i, row in enumerate(rows):
        if not row["effect"].startswith("try_replace "):
            continue
        lines = graph.splitlines()
        at = lines.index("block "+str(row["block"])) + 1
        while not lines[at].startswith("try_replace "):
            at += 1
        loc = next(t for t in lines[at].split() if t.startswith("@"))
        lines[at:at+1] = [f"export_aggregate {owner} {loc}", "return"]
        altered = [*rows[:i],dict(row,kind="ReturnStmt",effect=f"export_aggregate {owner} @{{loc}}"),
                   dict(row,kind="ReturnStmt",effect="return"),*rows[i+1:]]
        assert any(r["effect"].startswith("try_replace ") and
                   r["source_offset"] == row["source_offset"] for r in altered)
        try:
            check_correspondence("\n".join(lines)+"\n",altered,ast,selected,effects)
        except Unsupported as exc:
            assert "missing mandatory source call" in str(exc), exc
            refused.append(row["block"])
        else:
            raise AssertionError(("source operation omitted from reachable path",row))
    return baseline


with patch("check.check_correspondence",side_effect=remove_one):
    assert check(args)["status"]=="verified_with_trust"
assert len(set(refused)) == 4, refused
print(f"Each of {len(refused)} path-specialized replacement omissions independently rejected against unchanged C")
