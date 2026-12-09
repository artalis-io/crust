"""size_t's canonical type across target configurations (evidence for the correspondence rule).

Both correspondence checkers accept a size_t operand exactly when its canonical type (Clang's
desugared type) equals the configured canonical type of size_t, established from the translation
unit itself. Both routes admit only the pinned driver's native target (a non-native target is
refused before analysis; see the qualification case "another target configuration"), so this
script shows, with Clang alone, that the rule discriminates as it must on other ABIs: for each
target it dumps a small unit's AST and reports the canonical types of size_t, SIZE_MAX - x,
unsigned long and unsigned long long, and which of them the rule would accept.
"""
import argparse
import json
import subprocess
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--clang", required=True, type=Path)
opts = cli.parse_args()

UNIT = """
typedef __SIZE_TYPE__ size_t;
#define SIZE_MAX __SIZE_MAX__
size_t probe_size(size_t n) { return n; }
size_t probe_max(size_t n) { return SIZE_MAX - n; }
unsigned long probe_ulong(unsigned long n) { return n; }
unsigned long long probe_ullong(unsigned long long n) { return n; }
"""
# target: (canonical size_t, accepted operands)
EXPECTED = {
    "x86_64-pc-linux-gnu": ("unsigned long", {"size_t", "SIZE_MAX - x", "unsigned long"}),
    "aarch64-apple-darwin": ("unsigned long", {"size_t", "SIZE_MAX - x", "unsigned long"}),
    "x86_64-pc-windows-msvc": ("unsigned long long", {"size_t", "SIZE_MAX - x", "unsigned long long"}),
    "i386-pc-linux-gnu": ("unsigned int", {"size_t", "SIZE_MAX - x"}),
}


def canonical(t):
    return t.get("desugaredQualType", t.get("qualType"))


failed = []
for target, (want, accepted) in EXPECTED.items():
    run = subprocess.run([opts.clang, "-target", target, "-nostdinc", "-fsyntax-only", "-x", "c", "-",
                          "-Xclang", "-ast-dump=json"], input=UNIT, capture_output=True, text=True, timeout=60)
    ast = json.loads(run.stdout)
    size_type = {canonical(d["type"]) for d in ast["inner"] if d.get("kind") == "TypedefDecl" and d.get("name") == "size_t"}
    returns = {}
    for d in ast["inner"]:
        if d.get("kind") == "FunctionDecl" and d.get("name", "").startswith("probe_"):
            body = next(c for c in d["inner"] if c["kind"] == "CompoundStmt")
            value = body["inner"][0]["inner"][0]
            while value.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
                value = value["inner"][0]
            returns[d["name"]] = canonical(value["type"])
    names = {"probe_size": "size_t", "probe_max": "SIZE_MAX - x", "probe_ulong": "unsigned long",
             "probe_ullong": "unsigned long long"}
    got = {names[k] for k, v in returns.items() if size_type == {v}}
    ok = size_type == {want} and got == accepted
    print(f"{'ok  ' if ok else 'FAIL'} {target}: size_t is {sorted(size_type)}; operand types "
          f"{ {names[k]: v for k, v in returns.items()} }; accepted {sorted(got)}")
    if not ok:
        failed.append(target)
if failed:
    raise SystemExit(f"{len(failed)} target configurations differ from the expectation")
print(f"The canonical-type rule discriminates as required on {len(EXPECTED)} target configurations.")
