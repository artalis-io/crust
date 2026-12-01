"""Audit call-site preconditions present only in an imported redeclaration."""
from pathlib import Path
import subprocess
import sys
import tempfile

clang, plugin = map(Path, sys.argv[1:])
stem = """struct Byte { unsigned char value; };
void consume(struct Byte *);
void run(struct Byte *item) { consume(item); }
"""
with tempfile.TemporaryDirectory() as work:
    src = Path(work)/"unit.c"
    for extra, expected in [("", True), ("void consume(struct Byte *);", True),
                            ("void consume(struct Byte bytes[static 2]);", False)]:
        src.write_text(stem + extra)
        action = "crust-admission-audit"
        result = subprocess.run([clang, "-std=c11", "-fsyntax-only", "-Xclang", "-load",
            "-Xclang", plugin, "-Xclang", "-add-plugin", "-Xclang", action,
            *[word for arg in [str(Path(work)/"report.json"), "run", "--resource-operands"]
              for word in ["-Xclang", "-plugin-arg-"+action, "-Xclang", arg]], src],
            capture_output=True, text=True)
        assert (result.returncode == 0) == expected, result.stderr
        assert expected or "CR851" in result.stderr, result.stderr
print("Three external declarator and redeclaration checks")
