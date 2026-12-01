"""Attempt the closed producer profile using real initialization and first append."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument("--driver", type=Path, required=True)
p.add_argument("--system", type=Path, required=True)
args = p.parse_args()
# The primitive is required to handle BOTH null and nonnull input. Giving it
# allocate_nullable on every call would duplicate the nonnull old obligation.
overlay = {
    "version": 4,
    "primitives": {
        "malloc": {"effect": "allocate_nullable", "family": "heap"},
        "free": {"effect": "release", "family": "heap"},
        "realloc": {"effect": "replace_positive", "family": "heap"}},
    "resources": {"string": {"record": "kstring_t", "family": "heap", "fields": {
        "l": {"kind": "scalar", "equals": 1}, "m": {"kind": "size"},
        "s": {"kind": "owned_bytes", "count": "m", "extent": 3, "initialized_prefix": 2}}}},
    "functions": {
        "acquire": {"effect": "construct", "resource": "string", "parameters": []},
        "data": {"effect": "borrow_bytes", "resource": "string", "field": "s"},
        "dispose": {"effect": "consume", "resource": "string", "evidence": "definition"},
        "client": {"effect": "client", "parameters": []}}}
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    producer = folder / "producer.c"
    producer.write_text('''#include "kstring.h"
struct kstring_t *acquire(void) {
    kstring_t *s = malloc(sizeof(*s));
    if (!s) return NULL;
    ks_initialize(s);
    if (kputc('a', s) == EOF) { ks_free(s); free(s); return NULL; }
    return s;
}
const char *data(kstring_t *s) { return ks_str(s); }
void dispose(kstring_t *s) { ks_free(s); free(s); }
''')
    client = folder / "client.c"
    client.write_text('''struct kstring_t;
struct kstring_t *acquire(void);
const char *data(struct kstring_t *);
void dispose(struct kstring_t *);
void client(void) {
    struct kstring_t *s = acquire();
    if (!s) return;
    { const char *b = data(s); (void)b[0]; }
    dispose(s);
}
''')
    spec = folder / "effects.json"
    spec.write_text(json.dumps(overlay))
    result = subprocess.run([args.driver.resolve(), "--source", producer, "--client", client,
        "--contracts", spec, "-I", here.parent/"upstream", "--system", args.system],
        capture_output=True, text=True, timeout=90)
    report = json.loads(result.stdout)
    assert (result.returncode, report.get("status"), report.get("reason")) == (
        2, "unsupported", "unknown primitive effect"), report
    print("Legacy replacement-only overlay:", json.dumps(report))
    overlay["primitives"]["realloc"] = {"effect":"resize_nullable_positive", "family":"heap",
                                       "on_live_failure":"preserve"}
    spec.write_text(json.dumps(overlay))
    result = subprocess.run([args.driver.resolve(), "--source", producer, "--client", client,
        "--contracts", spec, "-I", here.parent/"upstream", "--system", args.system],
        capture_output=True, text=True, timeout=90)
    report = json.loads(result.stdout)
    assert (result.returncode, report.get("status"), report.get("reason")) == (
        2, "unsupported", "assignment used as an expression is unsupported"), report
    print("Conditional allocation overlay:", json.dumps(report))
