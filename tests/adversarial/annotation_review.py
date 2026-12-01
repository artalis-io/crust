"""Public CLI and ordinary C11 ABI/erasure checks, independent of the lowerer."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

PRELUDE = '''#include "crust.h"
struct Item { int x; };
CR_TRUST_CREATE struct Item *get(void);
CR_TRUST_DESTROY void drop(struct Item *);
CR_TRUST_INSPECT void observe(struct Item *);
CR_TRUST_MUTATE void change(struct Item *);
CR_TRUST_RETURN_SHARED struct Item *shared(struct Item *);
CR_TRUST_RETURN_MUT struct Item *exclusive(struct Item *);
'''

def source(statements):
    return PRELUDE + "CR_VERIFIED void work(int condition) {\n" + statements + "\n}\n"

def cases():
    owner = "CR_OWN struct Item *p = get();\n"
    cleanup = "\ndrop(CR_MOVE(p));"
    q = "CR_BORROW struct Item *q = shared(p);\n"
    e = "CR_MUT struct Item *q = exclusive(p);\n"
    yield "borrow-return", True, source(owner + q + "observe(q); CR_END(q);" + cleanup)
    yield "borrow-conditional-end", False, source(owner + q + "if (condition) CR_END(q);" + cleanup)
    yield "shared-blocks-exclusive", False, source(owner + q + "change(p); CR_END(q);" + cleanup)
    yield "exclusive-suspends-owner", False, source(owner + e + "observe(p); CR_END(q);" + cleanup)
    yield "exclusive-end-resumes-owner", True, source(owner + e + "change(q); CR_END(q); observe(p);" + cleanup)
    yield "end-twice", False, source(owner + q + "CR_END(q); CR_END(q);" + cleanup)
    yield "use-ended-return", False, source(owner + q + "CR_END(q); observe(q);" + cleanup)
    yield "wrong-result-permission", False, source(owner + q.replace("CR_BORROW","CR_MUT") + "CR_END(q);" + cleanup)
    yield "move-after-end", True, source(owner + q + "CR_END(q); CR_OWN struct Item *other = CR_MOVE(p); drop(CR_MOVE(other));")
    yield "wrong-generic-operand", False, source(owner + "CR_OWN struct Item *r = get(); drop(_Generic((p), default: (r)));"+cleanup)
    yield "end-hidden-side-effect", False, source(owner + q + "CR_END((observe(q), q));" + cleanup)
    yield "array-precondition-erased", False, source(owner + q + "CR_END(q);" + cleanup).replace(
        "shared(struct Item *);", "shared(struct Item p[static 2]);")
    yield "inspect-array-precondition-erased", False, source(owner + "observe(p);" + cleanup).replace(
        "observe(struct Item *);","observe(struct Item p[static 2]);")
    pair = source(owner + "CR_OWN struct Item *r=get(); CR_BORROW struct Item *s=select_item(p,r); "
                  "drop(CR_MOVE(p)); observe(s); CR_END(s); drop(CR_MOVE(r));").replace(
        "CR_VERIFIED void work", "CR_TRUST_RETURN_SHARED struct Item *select_item("
        "CR_BORROW struct Item *left, CR_LIFETIME_SOURCE struct Item *right);\nCR_VERIFIED void work")
    yield "explicit-second-origin", True, pair
    yield "renamed-origin-parameter", True, pair.replace("*right", "*private_spelling")
    yield "first-origin-protected", False, pair.replace("CR_BORROW struct Item *left, CR_LIFETIME_SOURCE struct Item *right",
                                                        "CR_LIFETIME_SOURCE struct Item *left, CR_BORROW struct Item *right")
    yield "premature-source-release", False, pair.replace("drop(CR_MOVE(p)); observe(s);","drop(CR_MOVE(r)); observe(s);")
    yield "ambiguous-origins", False, pair.replace("CR_LIFETIME_SOURCE struct Item *right","CR_BORROW struct Item *right")
    yield "two-origin-labels", False, pair.replace("CR_BORROW struct Item *left","CR_LIFETIME_SOURCE struct Item *left")
    yield "end-wrong-binding", False, source(owner + q + "CR_END(p);" + cleanup)

ORDINARY_API = '''#include "crust.h"
struct Item { int x; };
CR_TRUST_INSPECT void public_read(struct Item *);
'''
PROVIDER = '''#include "api.h"
void public_read(struct Item *p) { ++p->x; }
'''
CLIENT = '''#include "api.h"
static int calls;
static int effect(void) { ++calls; return 3; }
#define INDIRECT_END(x) CR_END(x)
#define INDIRECT_MOVE(x) CR_MOVE(x)
int main(void) {
    struct Item item = {0};
    int a[2] = {0};
    unsigned char buf[10] = {0};
    volatile int counter = 0;
    int (*fn)(void) = INDIRECT_MOVE(effect);
    _Static_assert(sizeof(INDIRECT_MOVE(a)) == sizeof(a), "array category");
    int n = INDIRECT_MOVE(effect());
    if (n != 3 || calls != 1) return 1;
    INDIRECT_MOVE(item.x) = 4;
    public_read(&item);
    if (item.x != 5) return 2;
    INDIRECT_END(counter++);
    INDIRECT_END(effect());
    INDIRECT_END(*(unsigned char (*)[effect()])buf);
    if (counter != 0 || calls != 1) return 3;
    return fn() == 3 && calls == 2 ? 0 : 4;
}
'''

def run(args):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for label, valid, program in cases():
            unit = work / "case.c"
            unit.write_text(program)
            result = subprocess.run([args.crust, "check", unit], capture_output=True, text=True)
            data = json.loads(result.stdout)
            row, = [r for r in data if r.get("function") == "work"]
            actual = row["status"]
            if valid:
                ok = result.returncode == 0 and actual == "verified_with_trust"
            else:
                ok = result.returncode != 0 and actual in {"rejected","unsupported"}
            if not ok:
                raise AssertionError((label, actual, row.get("message"), result.stderr))
        (work / "api.h").write_text(ORDINARY_API)
        (work / "provider.c").write_text(PROVIDER)
        (work / "client.c").write_text(CLIENT)
        for compiler in args.cc:
            flags = [compiler, "-std=c11", "-pedantic-errors", "-I", str(args.include.resolve())]
            for optimize in ("-O0", "-O2"):
                subprocess.run([*flags,optimize,"-c","provider.c","-o","provider.o"],check=True,cwd=work)
                subprocess.run([*flags,optimize,"client.c","provider.o","-o","program"],check=True,cwd=work)
                subprocess.run([work/"program"],check=True,cwd=work)
    print(f"{sum(1 for _ in cases())} source checks; {len(args.cc)*2} ordinary C11 compile/link/run configurations")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("crust", type=Path)
    p.add_argument("--cc", nargs="+", required=True)
    p.add_argument("--include", type=Path, default=Path(__file__).resolve().parents[2]/"include")
    run(p.parse_args())
