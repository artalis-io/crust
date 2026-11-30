"""Interface projection must retain whole-parent lifetime and borrowing rules."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
shared = "CR_BORROW struct Interface *first = &owner->base;"
before = source.index("CR_VERIFIED")
drop_view = source[:before] + "CR_TRUST_DESTROY void drop_view(struct Interface *v);\n" + source[before:]
cases = [
    ("positive", source, None),
    ("null parent", source.replace("if (!owner) return;", ""), "CR005"),
    ("destroy during shared loan", source.replace("inspect(first);", "free_wrapper(CR_MOVE(owner));"), "CR003"),
    ("move during exclusive loan", source.replace("update(editor);", "CR_OWN struct Wrapper *w = CR_MOVE(owner);"), "CR003"),
    ("mutate through shared loan", source.replace("inspect(first);", "update(first);"), "CR003"),
    ("shared/exclusive conflict", source.replace("CR_BORROW struct Interface *second", "CR_MUT struct Interface *second"), "CR003"),
    ("use after end", source.replace("update(editor);", "inspect(first);"), "CR001"),
    ("consuming interface", drop_view.replace("update(editor);", "drop_view(CR_MOVE(editor));"), "CR900"),
    ("recover parent by cast", source.replace("update(editor);", "CR_OWN struct Wrapper *w = (struct Wrapper *)editor;"), "CR900"),
    ("convert to owner", source.replace(shared, shared.replace("CR_BORROW", "CR_OWN")), "CR900"),
    ("wrong member position", source.replace("CR_INTERFACE struct Interface base; int state;", "int state; CR_INTERFACE struct Interface base;"), "CR900"),
    ("unannotated member", source.replace("CR_INTERFACE struct Interface base", "struct Interface base"), "CR900"),
    ("pointer payload", source.replace("int tag;", "int *tag;"), "CR900"),
    ("callback payload", source.replace("int tag;", "void (*cb)(void);"), "CR900"),
    ("bitfield payload", source.replace("int tag;", "unsigned tag:1;"), "CR900"),
    ("volatile payload", source.replace("int tag;", "volatile int tag;"), "CR900"),
    ("atomic payload", source.replace("int tag;", "_Atomic(int) tag;"), "CR900"),
    ("owned sibling", source.replace("int state;", "CR_OWN struct Interface *other;"), "CR900"),
    ("indirect base", source.replace(shared, shared.replace("&owner->base", "&(*owner).base")), "CR900"),
]
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "interface.c"
    for name, program, expected in cases:
        path.write_text(program)
        result = subprocess.run([exe, "check", path], capture_output=True, text=True)
        row, = json.loads(result.stdout)
        assert row.get("code") == expected, (name, row, result.stderr)
        assert result.returncode == (0 if expected is None else 1), (name, result)
        if expected is None:
            assert row["status"] == "verified_with_trust"
            assert "inspect=crust.interface.read_subobject" in row["trust"]
            assert "update=crust.interface.write_subobject" in row["trust"]
