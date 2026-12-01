"""Preserve private C layout; substitute a different field in its generated CFG."""
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch
import sys

here = Path(__file__).parent
sys.path.insert(0,str(here.parents[1]/"src/contracts"))
from check import check
from lower import Lower
from schema import Unsupported

parser = ArgumentParser()
for name in ("clang","kernel","audit"):
    parser.add_argument("--"+name, required=True,type=Path)
args = parser.parse_args()
args.source,args.client,args.contracts = here/"projected.c",here/"projected_client.c",here/"projected.json"
args.system,args.include,args.dump_dir,args.lean = [],[],None,None
original = Lower.lower

def corrupt(method):
    return original(method).replace("first_member owner base handle 0", "first_member owner items handle 0")

with patch.object(Lower,"lower",corrupt):
    try:
        check(args)
    except Unsupported as exc:
        if str(exc) != "serialized projection disagrees with source layout":
            raise
    else:
        raise AssertionError("incorrect projected field survived source validation")
