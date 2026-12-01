"""Check the frozen producer and independent validator on a conditional return."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("candidate", type=Path)
parser.add_argument("clang", type=Path)
args = parser.parse_args()
root = args.candidate / "crust"
sys.path[:0] = [str(root/"src/admission"), str(root/"src/contracts")]
from translation import Translation
from standalone_correspondence import check_inspection

row = dict(function="count", linkage="external", effect="inspect_shared", evidence="definition",
           parameter=dict(source=0, member="used", on_null=0))
with tempfile.TemporaryDirectory() as work:
    source = Path(work).resolve()/"conditional.c"
    source.write_text("struct stats { int used, spare; };\n"
                      "int count(const struct stats *p) { return p ? p->used : 0; }\n")
    tx = Translation(args.clang, [source], [], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, args.candidate/"build/src/admission/libcrust-admission-audit.so",
                          ["count"], resource_operands=True, layout_operands=True,
                          function_contracts=json.dumps([row]).encode())
        bound = tx.bound_inspections["count"]
        def compare(ir):
            check_inspection(ast, "count", row, dict(bound, ir=ir),
                             tx.layouts[str(source)]["count"], tx.integer_profile()["int"])
        graph = bound["ir"]
        compare(graph)
        guard, = [line for line in graph.splitlines() if " present " in line]
        words = guard.split()
        words[-2], words[-1] = words[-1], words[-2]
        for old, new in [(guard, " ".join(words)), ("return_int 0", "return_int 1"),
                         ("read_field 0 0 0", "read_field 0 0 1")]:
            assert old in graph and new != old
            try:
                compare(graph.replace(old, new))
            except ValueError:
                continue
            raise AssertionError(f"accepted altered source graph: {new}")
    finally:
        tx.close()
