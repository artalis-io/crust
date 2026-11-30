"""Independent regressions for borrowed first-member handles and callback escape."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

declarations = '''#include "crust.h"
struct View { int tag; };
struct A { CR_INTERFACE struct View base; int state; };
struct B { CR_INTERFACE struct View base; int state; };
CR_TRUST_CREATE struct A *make_a(void);
CR_TRUST_DESTROY void drop_a(struct A *);
CR_TRUST_DESTROY void drop_b(struct B *);
CR_TRUST_DESTROY void drop_view(struct View *);
CR_TRUST_INSPECT void inspect(struct View *);
extern void (*queue_callback)(struct View *);
CR_VERIFIED void use(void) {
  CR_OWN struct A *a = make_a();
  CR_BORROW struct View *v = &a->base;
'''
tail = """  inspect(v);
  CR_END(v);
  drop_a(CR_MOVE(a));
}
"""
cases = [
    ("real bounded view", declarations + tail, "verified_with_trust", None),
    ("unknown callback can retain", declarations + tail.replace("inspect(v);", "queue_callback(v);"),
     "unsupported", "CR900"),
    ("incompatible enclosing callback", declarations + tail.replace("inspect(v);",
     "void (*drop)(struct B *) = drop_b; drop((struct B *)v);"), "unsupported", "CR900"),
    ("unrelated owner recovery", declarations + tail.replace("inspect(v);",
     "CR_OWN struct B *other = (struct B *)v; drop_b(CR_MOVE(other));"), "unsupported", "CR900"),
    ("same-address interior free", declarations + tail.replace("inspect(v);", "drop_view(CR_MOVE(v));"),
     "unsupported", "CR900"),
    ("second owning permission", declarations + tail.replace("inspect(v);",
     "CR_OWN struct A *copy = a; drop_a(CR_MOVE(copy));"), "unsupported", "CR900"),
    ("expired view use", declarations + tail.replace("  inspect(v);\n", "").replace(
     "drop_a(CR_MOVE(a));", "drop_a(CR_MOVE(a)); inspect(v);"), "rejected", "CR001"),
    ("dead interior return", declarations.replace("CR_VERIFIED void use", "CR_VERIFIED struct View *use")
     + tail.replace("drop_a(CR_MOVE(a));", "drop_a(CR_MOVE(a)); return v;"), "unsupported", "CR900"),
    ("conditional legacy callback", declarations.replace("void use(void)", "void use(int retain)")
     + tail.replace("inspect(v);", "if (retain) queue_callback(v);"), "unsupported", "CR900"),
]
factory = declarations.split("CR_VERIFIED")[0] + """CR_RETURN_INTERFACE struct View *create(void) {
  CR_OWN struct A *a = make_a();
  return &a->base;
}
"""
cases.extend([
    ("owning export", factory, "verified_with_trust", None),
    ("export after enclosing destruction", factory.replace("return &a->base;", "drop_a(CR_MOVE(a)); return &a->base;"),
     "rejected", "CR001"),
    ("export during shared borrow", factory.replace("return &a->base;",
     "CR_BORROW struct View *v = &a->base; return &a->base;"), "rejected", "CR003"),
    ("converted unrelated exporting layout", factory.replace("return &a->base;",
     "return &((struct B *)a)->base;"), "unsupported", "CR900"),
    ("orphan owner on null export", factory.replace("create(void)", "create(int flag)").replace(
     "return &a->base;", "if (flag) return 0; return &a->base;"), "rejected", "CR004"),
])
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "interface_review.c"
    for label, src, status, code in cases:
        path.write_text(src)
        run = subprocess.run([sys.argv[1], "check", path], capture_output=True, text=True)
        if not run.stdout:
            raise SystemExit(f"{label}: missing verdict: {run.stderr}")
        row, = json.loads(run.stdout)
        if (row["status"], row.get("code"), run.returncode) != (status, code, 0 if code is None else 1):
            raise SystemExit(f"{label}: {row}, exit={run.returncode}")
