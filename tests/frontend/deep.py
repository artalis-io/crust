"""The deep destructor's call requires an installed field on every reaching path."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
install = "r->data = CR_MOVE(buf);"
deep = "deep_drop(outer, inner, CR_MOVE(r));"
extract = "buf = CR_MOVE(r->data);"
cases = [
    (source, "verified_with_trust", None),
    (source.replace(deep, "deep_drop(inner, inner, CR_MOVE(r));"), "rejected", "CR006"),
    (source.replace(deep, "deep_drop(outer, outer, CR_MOVE(r));"), "rejected", "CR006"),
    (source.replace(install, "if (install) " + install), "rejected", None),
    (source.replace(install, ""), "rejected", None),
    (source.replace(deep, extract + " " + deep), "unsupported", None),
    (source.replace(deep, "buffer_drop(inner, CR_MOVE(r->data)); " + deep), "rejected", "CR001"),
    (source.replace(deep, "reader_drop(outer, CR_MOVE(r));"), "rejected", "CR003"),
    (source.replace(deep, deep + " " + deep), "rejected", None),
    (source.replace(deep, deep.replace("CR_MOVE(r)", "r")), "unsupported", None),
    (source.replace(deep, "deep_drop(outer, inner, CR_MOVE(buf));"), "parse_error", None),
]
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "case.c"
    for program, expected, code in cases:
        path.write_text(program)
        run = subprocess.run([exe, "coverage", path], capture_output=True, text=True)
        if expected == "parse_error":
            assert run.returncode == 2, run
            continue
        assert run.returncode == (0 if expected == "verified_with_trust" else 1), run
        inventory = json.loads(run.stdout)
        row = inventory["functions"][-1]
        assert row["status"] == expected and (code is None or row["code"] == code), row
        if expected == "verified_with_trust":
            [entry] = [s for s in row["trust"] if s.startswith("deep_drop=crust.trust.alloc.deep_destroy ")]
            assert entry in inventory["trusted_declarations"]
            assert "deep_drop=crust.field.consume_child_first data" in row["trust"]
