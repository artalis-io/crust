"""Link two private record layouts to one public client without exposing either layout."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HEADER = """
typedef __SIZE_TYPE__ size_t;
typedef struct {
    void *(*get)(void *, size_t);
    void *(*resize)(void *, void *, size_t, size_t);
    void (*put)(void *, void *, size_t);
    void *ctx;
} Alloc;
typedef struct View View;
struct View { void (*destroy)(View *); };
View *small(Alloc *a);
View *wide(Alloc *a);
void *allocate(Alloc *a, size_t n);
void release(Alloc *a, void *p, size_t n);
"""

PROVIDER = '''#include "api.h"
typedef struct { View face; FIELDS } RECORD;
static int valid(const Alloc *a) { return a && a->get && a->resize && a->put; }
static void DESTROY(View *v) {
    RECORD *r = (RECORD *)v;
    release(r->allocator,r->bytes,r->extent);
    release(r->allocator,r,sizeof(RECORD));
}
View *FACTORY(Alloc *a) {
    if (!valid(a)) return 0;
    RECORD *r = allocate(a,sizeof(RECORD));
    if (!r) return 0;
    r->face.destroy = DESTROY;
    r->allocator = a;
    r->extent = EXTENT;
    r->bytes = allocate(a,r->extent);
    if (!r->bytes) { release(a,r,sizeof(RECORD)); return 0; }
    INIT
    return &r->face;
}
'''

CLIENT = '''#include "api.h"
void check(Alloc *a) {
    View *x = small(a);
    if (!x) return;
    View *y = wide(a);
    if (!y) { x->destroy(x); return; }
    const View *v = y;
    (void)v;
    View *z = _Generic((y), default: (y));
    x->destroy(x);
    z->destroy(z);
}
'''

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "api.h").write_text(HEADER)
    client = root / "client.c"
    client.write_text(CLIENT)
    command = [sys.argv[1], "-I", root, "--client", client, "check"]
    bindings = [("Small", "small", "drop_small", "Alloc *allocator; char *bytes; size_t extent;", "8", ""),
                ("Wide", "wide", "drop_wide", "size_t tag; size_t extent; char *bytes; Alloc *allocator;",
                 "128", "r->tag = 7;")]
    for record, factory, destroy, fields, extent, init in bindings:
        text = PROVIDER
        for key,value in [("RECORD",record),("FACTORY",factory),("DESTROY",destroy),
                          ("FIELDS",fields),("EXTENT",extent),("INIT",init)]:
            text = text.replace(key,value)
        source = root / (factory + ".c")
        source.write_text(text)
        overlay = root / (factory + ".json")
        overlay.write_text(json.dumps(dict(factory=factory, destructor=destroy, interface="View",
            concrete=record, projection="face", destructor_member="destroy", allocator_type="Alloc",
            allocator_parameter="a", allocator_field="allocator", child="bytes", child_size="extent",
            allocator_validation="valid", required_allocator_ops=["get","resize","put"],
            allocate="allocate",release="release")))
        command += ["--provider", source, overlay]
    run = subprocess.run(command, capture_output=True, text=True, timeout=60)
    if run.returncode:
        raise SystemExit(run.stdout + run.stderr)
    result = json.loads(run.stdout)
    assert result["client"]["producer_contracts"] == ["small","wide"]
    assert result["client"]["normal_paths"] == 3
    client.write_text(CLIENT.replace("z->destroy(z);", "z->destroy(z); z->destroy(z);"))
    run = subprocess.run(command, capture_output=True, text=True, timeout=60)
    assert run.returncode == 1 and "live nonnull package" in run.stdout, run
print("two private layouts verified against one client; repeated destruction rejected")
