"""Inject graph faults after actual source lowering while holding the native AST fixed."""
import argparse
from pathlib import Path
import sys
from unittest.mock import patch

here = Path(__file__).parent.resolve()
sys.path.insert(0, str(here.parents[1] / "src/contracts"))
from check import check, check_correspondence
from schema import Unsupported

cli = argparse.ArgumentParser()
for key in ("clang", "audit", "kernel"):
    cli.add_argument("--"+key, type=Path, required=True)
args = cli.parse_args()
args.source, args.client, args.contracts = [here / name for name in ("provider.c", "client.c", "effects.json")]
args.include, args.system, args.dump_dir, args.lean = [], [], None, None


def inject(mode):
    def altered(graph, rows, ast, selected, effects):
        lines = graph.splitlines()
        if mode == "branch":
            n = next(i for i, line in enumerate(lines) if line.startswith("present ") and
                     line.split()[-2] != line.split()[-1])
            w = lines[n].split()
            w[-1] = w[-2]
            lines[n] = " ".join(w)
        else:
            index = next(i for i, row in enumerate(rows) if row["effect"].startswith("destroy_with"))
            row = rows[index]
            marker = lines.index("block " + str(row["block"]))
            n = next(i for i in range(marker + 1, len(lines)) if lines[i].startswith("destroy_with"))
            rows = list(rows)
            if mode == "drop":
                del rows[index]
                del lines[n]
            else:
                rows[index] = dict(row, effect=row["effect"].replace(" 0 @", " 9 @"))
                lines[n] = lines[n].replace(" 0 @", " 9 @")
        return check_correspondence("\n".join(lines)+"\n", rows, ast, selected, effects)
    return altered


for mode, reason in (("drop","missing ownership-relevant"), ("family","source call differs"),
                     ("branch","serialized CFG differs")):
    with patch("check.check_correspondence", side_effect=inject(mode)):
        try:
            check(args)
        except Unsupported as exc:
            if reason not in str(exc):
                raise
        else:
            raise AssertionError("fault accepted: " + mode)
print("Detected lost source call, substituted allocator and diverted serialized branch")
