"""Alter both a byte instruction and its trace, keeping the parsed C source fixed."""
import argparse
from pathlib import Path
import sys
from unittest.mock import patch

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parents[2] / "src/contracts"))
from check import check, check_correspondence
from schema import Unsupported

parser = argparse.ArgumentParser(description=__doc__)
for tool in ("clang", "audit", "kernel"):
    parser.add_argument("--"+tool, type=Path, required=True)
args = parser.parse_args()
args.source, args.client, args.contracts = [root / f for f in ("provider.c", "client.c", "effects.json")]
# Deliberately unreachable: this test must fail during source validation.
args.include, args.system, args.dump_dir, args.lean = [], [], None, root / "no-checker"


def mutate(kind):
    def altered(graph, rows, *arguments, **kwargs):
        rows = list(rows)
        lines = graph.splitlines()
        i = next(i for i,row in enumerate(rows) if row["effect"].startswith("scalar_byte_read "))
        row = rows[i]
        j = next(j for j in range(lines.index("block "+str(row["block"]))+1,len(lines))
                 if lines[j].startswith("scalar_byte_read "))
        if kind == "omit":
            del lines[j]
            del rows[i]
        else:
            words = lines[j].split()
            if kind == "owner":
                words[1] = str(int(words[1])+1)
            if kind == "offset":
                words[2] = next(w[1] for l in lines if (w:=l.split())[:1]==["scalar_term"] and w[3:]==["param","0"])
            if kind == "end":
                words[3] = words[2]
            if kind == "permission":
                words[0] = "scalar_byte_write"
            lines[j] = " ".join(words)
            rows[i] = dict(row, effect=" ".join(words[:-1]+[row["effect"].split()[-1]]))
        return check_correspondence("\n".join(lines)+"\n", rows, *arguments, **kwargs)
    return altered


for kind in ("omit", "owner", "offset", "end", "permission"):
    with patch("check.check_correspondence", side_effect=mutate(kind)):
        try:
            check(args)
        except Unsupported as exc:
            assert any(s in str(exc) for s in ("symbolic byte","source parameter","source integer","scalar term")), (kind,str(exc))
            print(kind, str(exc))
        else:
            raise AssertionError("altered byte semantics accepted: "+kind)
