"""Copy the complete general-engine source and executable inputs to a new directory."""
import argparse
from pathlib import Path
import shutil
from run import adoption


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--snapshot", required=True, type=Path)
    args = parser.parse_args()
    args.snapshot.mkdir(parents=True, exist_ok=False)
    files = adoption.files(args)
    before = adoption.stamp(files)
    for name, source in files.items():
        dest = args.snapshot / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, dest)
        dest.chmod(dest.stat().st_mode & ~0o222)
    copied = {name: args.snapshot / name for name in files}
    if not (adoption.stamp(copied) == adoption.stamp(files) == before):
        raise ValueError("verifier changed during freeze")
    print(before["sha256"])


if __name__ == "__main__":
    main()
