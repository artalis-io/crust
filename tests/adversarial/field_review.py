"""Adversarial source-level checks for partial initialization and projected owners."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

declarations = '''#include "crust.h"
struct Alloc;
struct Data;
struct Reader { CR_OWN struct Data *data; };
CR_TRUST_ALLOC_TRY_CREATE struct Reader *make_reader(struct Alloc *a);
CR_TRUST_ALLOC_TRY_CREATE struct Data *make_data(struct Alloc *a);
CR_TRUST_ALLOC_DESTROY void drop_reader(struct Alloc *a, struct Reader *r);
CR_TRUST_ALLOC_DESTROY void drop_data(struct Alloc *a, struct Data *d);
CR_TRUST_ALLOC_DEEP_DESTROY void deep(struct Alloc *outer, struct Alloc *inner, struct Reader *r);
CR_VERIFIED void check(CR_ALLOCATOR struct Alloc *a, CR_ALLOCATOR struct Alloc *b, int flag) {
'''
body = '''    CR_OWN struct Reader *p = make_reader(a);
    if (!p) return;
    CR_OWN struct Data *d = make_data(b);
    if (!d) {
        drop_reader(a, CR_MOVE(p));
        return;
    }
    p->data = CR_MOVE(d);
    drop_data(b, CR_MOVE(p->data));
    drop_reader(a, CR_MOVE(p));
}
'''

install = "    p->data = CR_MOVE(d);"
release = "    drop_data(b, CR_MOVE(p->data));"
tail = release + "\n    drop_reader(a, CR_MOVE(p));"
deep = "deep(a,b,CR_MOVE(p));"
borrow = "CR_BORROW struct Data *s = p->data;"

# Each diagnostic identifies the failing source-level obligation.
cases = [
    ("valid", body, ""),
    ("detach from parent", body.replace(release, "    d = CR_MOVE(p->data);"), "CR900"),
    ("premature parent destruction", body.replace(release,
        f"    if (flag) drop_reader(a, CR_MOVE(p));\n{release}"), "CR003"),
    ("conditional install", body.replace(install, "    if (flag) " + install), "CR001"),
    ("child allocator mismatch", body.replace("drop_data(b,", "drop_data(a,"), "CR006"),
    ("missing failure cleanup", body.replace("        drop_reader(a, CR_MOVE(p));", ""), "CR004"),
    ("missing child cleanup", body.replace(release, ""), "CR003"),
    ("second release", body.replace(release, release + "\n" + release), "CR001"),
    ("install twice", body.replace(install, install + "\n" + install), "CR003"),
    ("coupled release after borrowing", body.replace(tail, f"    {borrow} CR_END(s); {deep}"), ""),
    ("coupled release during field borrow", body.replace(tail, f"    {borrow} {deep}"), "CR003"),
    ("direct release during field borrow", body.replace(tail, f"    {borrow}\n{tail}"), "CR003"),
    ("conditional released field", body.replace(tail,
        f"    if (flag) {{ {release} }}\n    {deep}"), "CR001"),
    ("coupled release after earlier child release", body.replace(tail,
        f"{release} {deep}"), "CR001"),
    ("coupled release across independent allocator paths", body.replace("= make_data(b);",
        "; if (flag) d = make_data(a); else d = make_data(b);").replace(tail, f"    {deep}"), "CR006"),
    ("loan before field installation", body.replace(install,
        f"    {borrow} CR_END(s);\n{install}"), "CR001"),
    ("conflicting field borrows", body.replace(tail,
        f"    {borrow} CR_MUT struct Data *m = p->data; CR_END(m); CR_END(s); {deep}"), "CR003"),
]

with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "field_review.c"
    for label, program, expected in cases:
        source.write_text(declarations + program)
        result = subprocess.run([sys.argv[1], "check", source], capture_output=True, text=True)
        rows = json.loads(result.stdout)
        row, = rows
        actual = (result.returncode, row["status"], row.get("code", ""))
        target = (0, "verified_with_trust", "")
        if expected:
            target = (1, "unsupported" if expected == "CR900" else "rejected", expected)
        if actual != target:
            raise SystemExit(f"{label}: expected {target}, got {actual}: {row}")
