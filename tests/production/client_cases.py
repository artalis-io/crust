"""Exercise package clients against Clang's actual C11 AST with no concrete layout."""
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/production"))
from translation import Translation
from client import check_client
from verify import Rejected

header = """typedef struct View View;
typedef struct Alloc Alloc;
struct View { void (*destroy)(View *); void (*retain)(View *); };
View *factory_a(Alloc *a);
View *factory_b(Alloc *a);
void noop(View *v);
"""
base = '''#include "api.h"
void client(Alloc *a) {
    View *owner = factory_a(a);
    if (!owner) return;
    View *next = _Generic((owner), default: (owner));
    {
        const View *loan = next;
        (void)loan;
    }
    next->destroy(next);
}
'''
factory_b = base.replace("factory_a(a)", "factory_b(a)")
both = base.replace("    next->destroy(next);","""    View *second = factory_b(a);
    if (!second) {next->destroy(next); return;}
    next->destroy(next);
    second->destroy(second);""")
cases = [
    ("normal", base, True),
    ("file assembly", base + '\n__asm__("");\n', False),
    ("second implementation", factory_b, True),
    ("both factories", both, True),
    ("remove failure check", base.replace("if (!owner) return;", ""), False),
    ("duplicate owner", base.replace("_Generic((owner), default: (owner))","owner"), False),
    ("retained loan", base.replace("(void)loan;","noop(next);"), False),
    ("loan outlives owner", base.replace("(void)loan;","next->destroy(next); (void)loan;"), False),
    ("double release", base.replace("next->destroy(next);","next->destroy(next); next->destroy(next);"), False),
    ("wrong receiver", both.replace("next->destroy(next);\n    second->destroy(second);",
                                    "next->destroy(second);\n    second->destroy(second);"), False),
    ("replaced destructor", base.replace("next->destroy(next);", "next->destroy = noop; next->destroy(next);"), False),
    ("different slot", base.replace("next->destroy(next);", "next->retain(next);"), False),
    ("read after move", base.replace("if (!owner) return;", "if (!owner) return;").replace(
        "next->destroy(next);", "if (!owner) return; next->destroy(next);"), False),
    ("leaked live result", base.replace("next->destroy(next);", ""), False),
    ("hidden cleanup on local", base.replace("void client", "void hidden(View **v);\nvoid client").replace(
        "View *owner =", "View *owner __attribute__((cleanup(hidden))) ="), False),
]
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root/"api.h").write_text(header)
    inputs = []
    for i,(label, text, ok) in enumerate(cases):
        p = root / f"case_{i}.c"
        p.write_text(text)
        inputs.append(p)
    namespace = Translation(sys.argv[1], inputs, [root], [], [])
    try:
        public = {name: {"interface":"View","destructor_member":"destroy","signature":"View *(Alloc *)"}
                  for name in ("factory_a","factory_b")}
        for path,(label,_,ok) in zip(inputs,cases):
            ast,_ = namespace.parse(path)
            try:
                result = check_client(ast,"client",public)
            except Rejected:
                if ok: raise
            else:
                if not ok or result["open_obligations_at_exit"]:
                    raise AssertionError((label,result))
    finally:
        namespace.close()
print(f"{len(cases)} production-client cases passed")
