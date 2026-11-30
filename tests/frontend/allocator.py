"""Check allocator agreement both at the failed second allocation and after moves."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

exe, path = sys.argv[1:]
original = Path(path).read_text()
with tempfile.TemporaryDirectory() as directory:
    fixture = Path(directory) / "case.c"

    def check(source, status, code=None):
        fixture.write_text(source)
        run = subprocess.run([exe, "coverage", fixture], capture_output=True, text=True)
        assert run.returncode == (0 if status == "verified_with_trust" else 1), run
        inventory = json.loads(run.stdout)
        row = inventory["functions"][-1]
        assert row["status"] == status and (code is None or row["code"] == code), row
        return row, inventory

    row, inventory = check(original, "verified_with_trust")
    assert "cleanup.a=crust.allocator.valid_stable struct Alloc *" in row["trust"]
    assert "cleanup.b=crust.allocator.valid_stable struct Alloc *" in row["trust"]
    assert all(decl in row["trust"] for decl in inventory["trusted_declarations"])
    check(original.replace("reader_drop(a, CR_MOVE(r));", "reader_drop(b, CR_MOVE(r));", 1), "rejected", "CR006")
    check(original.replace("reader_drop(a, CR_MOVE(r));", "", 1), "rejected", "CR004")
    check(original.replace("data_drop(b, CR_MOVE(last));", "data_drop(a, CR_MOVE(last));"), "rejected", "CR006")
    check(original.replace("reader_new(a);", "reader_new((struct Alloc *)b);"), "unsupported")
    check(original.replace("CR_OWN struct Reader *r =", "a = b; CR_OWN struct Reader *r ="), "unsupported")
    check(original.replace("CR_ALLOCATOR struct Alloc *a,", "struct Alloc *a,"), "unsupported")
    hidden = original.replace("struct Alloc;", "struct Alloc {int x;}; extern int effect(void);")
    check(hidden.replace("CR_ALLOCATOR struct Alloc *a,", "CR_ALLOCATOR struct Alloc a[effect()],"), "unsupported")
    chain = original.replace("CR_VERIFIED void cleanup", "CR_VERIFIED static void cleanup")
    check(chain + "\nCR_VERIFIED void f(CR_ALLOCATOR struct Alloc *a) {cleanup(a,a);}\n", "unsupported")
