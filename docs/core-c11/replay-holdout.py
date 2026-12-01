"""Reproduce the independent Core C11 holdout from pinned local Git objects."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    records = json.loads((folder / "holdout.json").read_text())
    for row in records["cases"]:
        repo = args.workspace / row["project"]
        source = []
        for part in row["source_parts"]:
            text = subprocess.check_output(["git", "-C", repo, "show", row["revision"] + ":" + part["file"]])
            assert hashlib.sha256(text).hexdigest() == part["file_sha256"], part["file"]
            start, end = part["lines"]
            segment = b"".join(text.splitlines(keepends=True)[start - 1:end])
            assert hashlib.sha256(segment).hexdigest() == part["section_sha256"], part["file"]
            source.append(segment.decode())
        with tempfile.TemporaryDirectory() as work:
            unit = Path(work) / "holdout.c"
            unit.write_text(records["prologue"] + "\n".join(source) + row["test_main"])
            exe = Path(work) / "holdout"
            subprocess.run([args.cc, "-std=c11", "-pedantic-errors", "-Werror",
                            "-Wall", "-Wextra", str(unit), "-o", str(exe)], check=True)
            subprocess.run([exe], check=True)
        print(row["project"], row["entry"], "fixture compiled and boundary examples passed")


if __name__ == "__main__":
    main()
