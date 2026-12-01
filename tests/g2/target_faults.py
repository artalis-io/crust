"""Inject internally plausible graph declarations under an unchanged compilation profile."""
import argparse
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1] / "src/contracts"))
from check import check
from lower import Lower
from schema import Unsupported

parser = argparse.ArgumentParser()
for name in ("clang","audit","kernel","system"):
    parser.add_argument("--"+name, type=Path, required=True)
args = parser.parse_args()
source = HERE.parent / "g1/json-c-0.18"
args.source, args.client, args.contracts = source / "arraylist.c", HERE / "client.c", HERE / "contracts.json"
args.system, args.include, args.dump_dir, args.lean = [args.system], [source], None, None
lower = Lower.lower

for label, tag, change, reason in [
    ("same-width wrong size rank", "scalar_target", lambda w: w[:6]+["u64r5"]+w[7:], "native compilation profile"),
    ("foreign pointer ABI", "scalar_target", lambda w: w[:7]+["4"]+w[8:], "native compilation profile"),
    ("strengthened entry count bound", "scalar_field", lambda w: w[:2]+["16"], "native element extent"),
    ("different entry field value", "scalar_term", lambda w: w[:-1]+["4"], "entry scalar invariant"),
]:
    def altered(self):
        graph = lower(self)
        if self.role != "mutate":
            return graph
        rows = graph.splitlines()
        index = next(i for i,row in enumerate(rows) if row.startswith(tag+" ") and
                     (tag!="scalar_term" or row.split()[3]=="invariant"))
        rows[index] = " ".join(change(rows[index].split()))
        return "\n".join(rows)+"\n"
    try:
        with patch.object(Lower, "lower", altered):
            check(args)
    except Unsupported as exc:
        assert reason in str(exc), (label, exc)
    else:
        raise AssertionError(label)
print("Four compilation-profile or entry-contract substitutions refused")
