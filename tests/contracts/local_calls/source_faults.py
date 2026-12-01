"""Coordinated substitutions may be safe CFGs but fail against the unchanged source."""
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parents[2]/"src/admission"),str(here.parents[2]/"src/contracts")]
from translation import Translation
from typed_memory_correspondence import check

clang, audit, kernel = map(Path, sys.argv[1:])
src = here/"snapshots.c"
row = dict(function="observed",linkage="external",effect="scalar_function",parameter=[],evidence="definition")
tx = Translation(clang,[src],[],[],[],scoped_admission=True)
try:
    ast,_ = tx.parse(src,audit,["observed"],resource_operands=True,layout_operands=True,
                     function_contracts=json.dumps([row]).encode())
    graph = tx.lowered["observed"]["ir"]
    check(tx,ast,src,"observed",graph)
    for old,new in [("call_local 9 5 5","call_local 7 5 5"),("call_local 7 5 6","call_local 7 5 5"),
                    ("return_value 5 8","return_value 5 5"),("return_value 9 1","return_value 9 0")]:
        assert old in graph
        changed = graph.replace(old,new)
        subprocess.run([kernel],input=changed,text=True,check=True)
        try:
            check(tx,ast,src,"observed",changed)
        except ValueError:
            pass
        else:
            raise AssertionError(f"source validator admitted {new}")
finally:
    tx.close()
