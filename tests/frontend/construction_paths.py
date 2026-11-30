"""Check cleanup when the third allocation fails after the child is installed."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
prefix = source.split("    reader->data = CR_MOVE(buffer);")[0]
program = prefix + """    reader->data = CR_MOVE(buffer);
    CR_OWN struct Buffer *scratch = new_buffer(buffers);
    if (!scratch) goto cleanup;
    free_buffer(buffers, CR_MOVE(scratch));
cleanup:
    free_buffer(buffers, CR_MOVE(reader->data));
    free_reader(a, CR_MOVE(reader));
}
"""
def check(text, expected):
    path.write_text(text)
    run = subprocess.run([exe, "check", path], capture_output=True, text=True)
    row = json.loads(run.stdout)[-1]
    assert (run.returncode, row.get("code")) == expected, row

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "construction.c"
    check(program, (0, None))
    check(program.replace("if (!scratch) goto cleanup;", "if (!scratch) return;"), (1, "CR004"))
    check(program.replace("free_reader(a, CR_MOVE(reader));", "free_reader(buffers, CR_MOVE(reader));", 1), (1, "CR006"))
    check(program.replace("free_buffer(buffers, CR_MOVE(scratch));", "free_buffer(a, CR_MOVE(scratch));"), (1, "CR006"))
