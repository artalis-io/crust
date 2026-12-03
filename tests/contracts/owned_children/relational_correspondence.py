"""Differentiate native resource execution from correspondence with the configured C body."""
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
src = here / "two_children.c"
sys.path[:0] = [str(here.parents[2] / "src" / part) for part in ("admission","contracts")]
from function_effects import normalize
from translation import Translation
from typed_memory_correspondence import check

clang, plugin, kernel = map(Path,sys.argv[1:])
rows = [normalize(row) for row in json.loads((here / "caller.json").read_text())]

def native(graph):
    return subprocess.run([kernel,"--expect-return","0"],input=graph,text=True,capture_output=True)

def replace(graph, old, new):
    assert graph.count(old) == 1, old
    return graph.replace(old,new)

tx = Translation(clang,[src],[],[],[],scoped_admission=True)
try:
    ast,_ = tx.parse(src,plugin,["lifecycle"],function_contracts=json.dumps(rows).encode(),
                     layout_operands=True,resource_operands=True)
    graph = tx.lowered["lifecycle"]["ir"]
    def compare(candidate):
        return check(tx,ast,src,"lifecycle",candidate,declarations=rows)
    assert compare(graph)["feasible_source_paths"] == 4
    assert native(graph).returncode == 0
    for change in [
        ("consume_child 17 0 0 0 9 0","consume_child 17 0 0 1 9 0"),
        ("consume_child 17 0 0 0 9 0\n",""),
        ("params exclusive 8","params shared 8"),
        ("place 7 @34","place 8 @34"),
        ("destroy_with 9 0 @13","destroy_with 8 0 @13"),
        ("destroy_with 9 0 @13","destroy_with 9 0 @13\n  destroy_with 9 0 @13"),
        ("extent_literal 6 4","extent_literal 6 2"),
        ("destroy_with 5 0 @36","set_null 3 @36\n  destroy_with 5 0 @36"),
        ("load_root 5 1 0 1","load_root 3 1 0 0"),
    ]:
        candidate = replace(graph,*change)
        assert native(candidate).returncode != 0, change
        try:
            compare(candidate)
        except (ValueError, KeyError, IndexError):
            pass
        else:
            raise AssertionError(change)
    # Both siblings have the same type, extent and allocator. Renaming every
    # serialized field projection consistently preserves graph-level safety.
    swap = graph.replace("field 1 0 0","field 1 0 X").replace("field 1 0 1","field 1 0 0").replace("field 1 0 X","field 1 0 1")
    swap = swap.replace("root 5 1 0 1","root 5 1 0 0").replace("consume_child 17 0 0 0","consume_child 17 0 0 1")
    assert native(swap).returncode == 0
    try:
        compare(swap)
    except ValueError:
        pass
    else:
        raise AssertionError("coordinated field substitution accepted against unchanged source")
finally:
    tx.close()
