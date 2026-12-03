"""Check the two pointer assignments against their configured C operand trees."""
import copy
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / "src/admission"))
from translation import Translation, validate_assignment_layouts

source = here / "two_children.c"
tx = Translation(Path(sys.argv[1]), [source], [], [], [], scoped_admission=True)
try:
    ast, _ = tx.parse(source, Path(sys.argv[2]), ["lifecycle"], resource_operands=True,
                      layout_operands=True)
    layout = tx.layouts[str(source)]
    sites = [key for key, row in layout["lifecycle"].items()
             if row.get("kind") == "pointer_call_assignment"]
    assert len(sites) == 2
    left, right = sites
    a, b = [layout["lifecycle"][site] for site in sites]
    assert a["field"] != b["field"] and a["callee"] == b["callee"]
    for keys in [("field", "ordinal"), ("destination", "base", "field", "ordinal"),
                 ("call", "argument", "operand"), tuple(a)]:
        corrupt = copy.deepcopy(layout)
        for key in keys:
            corrupt["lifecycle"][left][key] = b[key]
            corrupt["lifecycle"][right][key] = a[key]
        try:
            validate_assignment_layouts(ast, corrupt, ["lifecycle"])
        except ValueError as exc:
            assert "pointer assignment" in str(exc)
        else:
            raise AssertionError(f"accepted swapped operands {keys}")
    del layout["lifecycle"][left]
    try:
        validate_assignment_layouts(ast, layout, ["lifecycle"])
    except ValueError as exc:
        assert "pointer assignment" in str(exc)
    else:
        raise AssertionError("accepted omitted assignment")
finally:
    tx.close()
