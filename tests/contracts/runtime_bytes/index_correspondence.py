"""Corrupt proof-only conversions while preserving the original C subscripts."""
import argparse
from pathlib import Path
import sys
from unittest.mock import patch

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / "src/contracts"))
from check import check, check_correspondence
from schema import Unsupported

parser = argparse.ArgumentParser(description=__doc__)
for tool in ("clang", "audit", "kernel"):
    parser.add_argument("--" + tool, required=True, type=Path)
args = parser.parse_args()
args.source = here / "provider.c"
args.client = here / "acquire_client.c"
args.contracts = here / "acquire.json"
args.include, args.system, args.dump_dir, args.lean = [here], [], None, here / "unreachable-checker"

def corrupt(graph, rows, *arguments, **kwargs):
    lines = graph.splitlines()
    writes = [l.split() for l in lines if l.startswith("scalar_byte_write ")]
    assert len(writes) == 2
    slot = writes[1][2]
    i = next(i for i, line in enumerate(lines) if line.startswith("scalar_term " + slot + " "))
    conversion = lines[i].split()
    assert conversion[3] == "cast"
    # Use the first index's value as the operand of the second conversion.
    # Both original source integers have the same type.
    first = next(l.split() for l in lines if l.startswith("scalar_term " + writes[0][2] + " "))
    assert first[3] == "cast" and first[4] != conversion[4]
    conversion[4] = first[4]
    lines[i] = " ".join(conversion)
    return check_correspondence("\n".join(lines)+"\n",rows,*arguments,**kwargs)

with patch("check.check_correspondence", side_effect=corrupt):
    try:
        check(args)
    except Unsupported as exc:
        assert "source literal differs" in str(exc), exc
        print("wrong original C index operand refused")
    else:
        raise AssertionError("incorrect index conversion accepted")
