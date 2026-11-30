"""Ownership-consuming dispatch through an immutable, contract-typed C table."""
from pathlib import Path
import tempfile
import sys
import json
import subprocess

exe, fixture = sys.argv[1:]
source = Path(fixture).read_text()
table = """
struct Destructors {
    CR_DEEP_CALLBACK void (*release)(struct Alloc *, struct Alloc *, struct Reader *);
};
static const struct Destructors ops = {deep_drop};
"""
source = source.replace("CR_VERIFIED", table + "\nCR_VERIFIED")
call = "ops.release(outer, inner, CR_MOVE(r));"
source = source.replace("deep_drop(outer, inner, CR_MOVE(r));", call)
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "case.c"
    for old, new, expected in [
        ("", "", ""),
        ("static const struct Destructors", "static struct Destructors", "CR900"),
        ("static const struct Destructors", "const struct Destructors", "CR900"),
        ("CR_DEEP_CALLBACK ", "", "CR900"),
        ("CR_TRUST_ALLOC_DEEP_DESTROY ", "", "CR900"),
        ("static const struct Destructors", "static const volatile struct Destructors", "CR900"),
        ("static const struct Destructors", "static _Thread_local const struct Destructors", "CR900"),
        ("static const struct Destructors ops =", "static const struct Destructors ops; static const struct Destructors ops =", "CR900"),
        ("{deep_drop}", "{(void (*)(struct Alloc *, struct Alloc *, struct Reader *))deep_drop}", "CR900"),
        ("{deep_drop}", "{0}", "CR900"),
        ("{deep_drop}", "{.release = deep_drop}", ""),
        ("struct Destructors {", "struct Destructors { int extra;", "CR900"), # initializer adjusted below
        ("struct Destructors {", "union Destructors {", "CR900"), # declaration adjusted below
        ("ops.release(", "(*(&ops)).release(", "CR900"),
        ("ops.release(", "(install ? ops : ops).release(", "CR900"),
        ("ops.release(", "((void)(install++), ops).release(", "CR900"),
        ("ops.release(", "_Generic((ops), default: ops.release)(", "CR900"),
        (call, call + call, "CR001"),
        (call, call.replace("outer, inner", "inner, outer"), "CR006"),
        (call, call.replace("CR_MOVE(r)", "r"), "CR900"),
    ]:
        program = source.replace(old, new) if old else source
        if new == "union Destructors {":
            program = program.replace("static const struct Destructors", "static const union Destructors")
        if new == "struct Destructors { int extra;":
            program = program.replace("{deep_drop}", "{.release = deep_drop}")
        path.write_text(program)
        run = subprocess.run([exe,"check",path], capture_output=True,text=True)
        row, = json.loads(run.stdout)
        assert row.get("code","") == expected and run.returncode == bool(expected), row
        if not expected:
            assert "ops.release=crust.callback.deep_destroy deep_drop" in row["trust"]
