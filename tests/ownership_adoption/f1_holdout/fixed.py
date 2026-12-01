"""Run an existing fixed campaign against a supplied frozen source/binary manifest."""
import argparse
import importlib.util
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__, add_help=False)
    parser.add_argument("--cohort-runner", choices=("corpus", "holdout_next"), required=True)
    parser.add_argument("--snapshot", type=Path, required=True)
    args, original_args = parser.parse_known_args()
    script = Path(__file__).resolve().parent.parent / args.cohort_runner / "run.py"
    spec = importlib.util.spec_from_file_location("fixed_adoption", script)
    campaign = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(campaign)
    corpus = campaign if args.cohort_runner == "corpus" else campaign.baseline
    snapshot = args.snapshot.resolve(strict=True)
    corpus.files = lambda options: {
        path.relative_to(snapshot).as_posix(): path for path in snapshot.rglob("*")
        if path.is_file() and "__pycache__" not in path.parts
    }
    sys.argv = [str(script), *original_args]
    campaign.main()


if __name__ == "__main__":
    main()
