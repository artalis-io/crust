"""An owning interface result must retain resource identity and allocator provenance."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
final = "return &wrapper->base;"
plain = source.replace("CR_TRUST_ALLOC_TRY_CREATE", "CR_TRUST_TRY_CREATE").replace(
    "create(struct Allocator *a);", "create(void);").replace("create(a);", "create();").replace(
    "new_interface(CR_ALLOCATOR struct Allocator *a)", "new_interface(void)")
moved = source.replace(final, "CR_OWN struct Wrapper *next = CR_MOVE(wrapper); return &next->base;")
second = "struct Other { CR_INTERFACE struct Interface base; };\nCR_TRUST_ALLOC_TRY_CREATE struct Other *other(struct Allocator *a);\n"
two_types = source.replace("CR_RETURN_INTERFACE", second + "CR_RETURN_INTERFACE").replace(
    "if (!wrapper) return 0;", "if (!wrapper) { CR_OWN struct Other *o = other(a); return &o->base; }")
# Declare both handles at function scope to reach layout checking on both returns.
two_types = two_types.replace("if (!wrapper) { CR_OWN struct Other *o = other(a);",
                               "CR_OWN struct Other *o; if (!wrapper) { o = other(a);")
cases = [
    ("source", source, "verified_with_trust"),
    ("identity after move", moved, "verified_with_trust"),
    ("default allocator", plain, "verified_with_trust"),
    ("missing null guard", source.replace("if (!wrapper) return 0;", ""), "rejected"),
    ("live loan", source.replace(final, "CR_BORROW struct Interface *view = &wrapper->base; " + final), "rejected"),
    ("leak on null return", source.replace("if (!wrapper)", "if (wrapper)"), "rejected"),
    ("moved owner", source.replace(final, "CR_OWN struct Wrapper *next = CR_MOVE(wrapper); " + final), "rejected"),
    ("residual owner", source.replace(final, "CR_OWN struct Wrapper *extra = create(a); " + final), "rejected"),
    ("mixed origin", two_types, "unsupported"),
    ("null only", source.replace(final, "return 0;"), "unsupported"),
    ("nonfirst", source.replace("CR_INTERFACE struct Interface base; int state;", "int state; CR_INTERFACE struct Interface base;"), "unsupported"),
    ("raw cast", source.replace(final, "return (struct Interface *)wrapper;"), "unsupported"),
    ("two domains", source.replace("new_interface(CR_ALLOCATOR struct Allocator *a)", "new_interface(CR_ALLOCATOR struct Allocator *a, CR_ALLOCATOR struct Allocator *b)"), "unsupported"),
    ("conflicting family", plain.replace("new_interface(void)", "new_interface(CR_ALLOCATOR struct Allocator *a)"), "rejected"),
    ("consumer isolation", source + "\nCR_VERIFIED void consume(CR_ALLOCATOR struct Allocator *a) { CR_OWN struct Interface *v = new_interface(a); }", "unsupported"),
    ("scope", '#include "crust.h"\nstruct Interface;\nvoid f(void) { CR_RETURN_INTERFACE struct Interface *local(void); }', "input_failure"),
    ("declaration only", '#include "crust.h"\nstruct Interface;\nCR_RETURN_INTERFACE struct Interface *missing(void);', "unsupported"),
]
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "case.c"
    for name, program, expected in cases:
        path.write_text(program)
        run = subprocess.run([exe, "dump-ir", path], text=True, capture_output=True)
        if expected == "input_failure":
            assert run.returncode == 2, (name, run)
            continue
        rows = json.loads(run.stdout)
        row = rows[-1]
        assert row["status"] == expected, (name, row)
        if expected == "verified_with_trust":
            assert run.returncode == 0
            contract = row["return_contract"]
            assert contract["origin_struct"] == "Wrapper" and contract["interface_struct"] == "Interface"
            assert contract["member"] == "base" and contract["nullable"]
            assert contract["allocator"]["kind"] == ("default" if program == plain else "parameter")
            assert "export_null" in row["ir"] and "export" in row["ir"]
            for cmd in ("contracts", "coverage"):
                inventory = json.loads(subprocess.check_output([exe, cmd, path]))
                assert inventory["verified_interface_returns"] == {"new_interface":contract}
        else:
            assert run.returncode == 1 and "return_contract" not in row
