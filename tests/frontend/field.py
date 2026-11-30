"""Check the two-stage allocation, installed-field lifetime, and cleanup order."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
install = "reader->data = CR_MOVE(buffer);"
release = "free_buffer(buffers, CR_MOVE(reader->data));"
parent = "free_reader(a, CR_MOVE(reader));"
cases = [
    ("positive", source, None),
    ("missing failure cleanup", source.replace("        " + parent, ""), "CR004"),
    ("parent allocated by a", source.replace(parent, "free_reader(buffers, CR_MOVE(reader));"), "CR006"),
    ("buffer allocated by buffers", source.replace(release, release.replace("buffers", "a")), "CR006"),
    ("release parent first", source.replace(release, parent + "\n    " + release), "CR003"),
    ("parent still owns child", source.replace(release, ""), "CR003"),
    ("field installation requires non-null parent", source.replace("if (!reader) return;", ""), "CR005"),
    ("second installation", source.replace(install, install + "\n    " + install), "CR003"),
    ("double field release", source.replace(release, release + "\n    " + release), "CR001"),
    ("field read before install", source.replace(install, release + "\n    " + install), "CR001"),
    ("use after transfer", source.replace(install, install + "\n    free_buffer(buffers, CR_MOVE(buffer));"), "CR001"),
    ("live shared field loan", source.replace(release, "CR_BORROW struct Buffer *s = reader->data;\n    " + release + "\n    CR_END(s);"), "CR003"),
    ("ended exclusive field loan", source.replace(release, "CR_MUT struct Buffer *s = reader->data;\n    CR_END(s);\n    " + release), None),
    ("use loan after release", source.replace(release, "CR_MUT struct Buffer *s = reader->data; CR_END(s); " + release + " CR_END(s);"), "CR001"),
    ("prohibit parent move", source.replace(release, "CR_OWN struct Reader *r2 = CR_MOVE(reader); " + release), "CR900"),
    ("prohibit parent borrow", source.replace(install, "CR_BORROW struct Reader *s = reader; CR_END(s); " + install), "CR900"),
    ("prohibit field copy", source.replace(install, "reader->data = buffer;"), "CR900"),
    ("prohibit field extraction", source.replace(release, "buffer = CR_MOVE(reader->data);"), "CR900"),
    ("multi-field record", source.replace("struct Buffer *data;", "struct Buffer *data; int extra;"), "CR900"),
]
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "case.c"
    for name, program, expected in cases:
        path.write_text(program)
        result = subprocess.run([exe, "check", path], capture_output=True, text=True)
        rows = json.loads(result.stdout)
        row, = rows
        assert row.get("code") == expected, (name, row, expected)
        assert result.returncode == (0 if expected is None else 1), (name, result)
        if expected is None:
            assert row["status"] == "verified_with_trust"
            assert "new_reader=crust.field.fresh_empty" in row["trust"]
            assert "free_reader=crust.field.shallow_release" in row["trust"]
