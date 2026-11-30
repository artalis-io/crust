import json
import pathlib
import shutil
import subprocess
import sys
import tempfile

crust, clang, root = sys.argv[1:]
root = pathlib.Path(root)
with tempfile.TemporaryDirectory() as tmp:
    path = pathlib.Path(tmp)
    src = path / "sample.c"
    shutil.copy(root / "examples/transfer.c", src)
    args = [clang, "--no-default-config", "-xc", "-std=c11", "-pedantic-errors", "-Werror",
            "-nostdinc", "-I", str(root / "include"), "-c", src.name, "-o", "sample.o"]
    entry = dict(directory=tmp, file=src.name, arguments=args)

    def check(db, expect):
        (path / "compile_commands.json").write_text(db if isinstance(db, str) else json.dumps(db))
        result = subprocess.run([crust, "check", "-p", tmp, str(src)], capture_output=True)
        if (result.returncode == 0) != expect:
            raise SystemExit(f"{db!r}: {result.returncode} {result.stdout!r} {result.stderr!r}")

    check([entry], True)
    check([entry, entry], False)
    check("[" * 4000 + json.dumps([entry]) + "]" * 4000, False)
    check([dict(entry, command="clang sample.c")], False)
    check([dict(entry, arguments=args + ["-Xclang", "-load"])], False)
    check([dict(entry, arguments=["cc"] + args[1:])], False)
    check([dict(entry, arguments=args[:1] + ["--target=wasm32"] + args[1:])], False)
    check([dict(entry, file="else.c")], False)
    check(json.dumps([entry]).replace('"arguments":', '"arguments": [], "arguments":'), False)
    alternate = path / "alternate"
    alternate.mkdir()
    src.write_text(src.read_text() + '\n#include "api.h"\n')
    (path / "api.h").write_text("CR_VERIFIED void local(void) {}\n")
    (alternate / "sample.c").hardlink_to(src)
    (alternate / "api.h").write_text("CR_VERIFIED void local(void);\n")
    check([entry], True)
    nested_args = args.copy()
    nested_args[10] = "alternate/sample.c"
    check([dict(entry, file=nested_args[10], arguments=nested_args)], False)
    (path / "crust.h").write_text("/* conflicting local header */")
    check([entry], False)
    if (path / "sample.o").exists():
        raise SystemExit("adapter executed the production compile command")
