"""Seal a separate Keel-only sample excluding every previous benchmark member."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cohort100"))
from select_cohort import DATA, REPO, load, membership_exclusions, project_cases

SEED = "CRust:F1:core-c11:keel-only:100:v1"
QUOTAS = {"ownership_transfer": 10, "conditional_cleanup": 18, "borrowing": 18,
          "allocation": 18, "destruction": 18, "field_access": 18}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=REPO.parent)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    prior = membership_exclusions()
    prior.update((r["project"], r["function"]) for r in load(HERE.parent/"cohort100/manifest.json")["cases"])
    cases, frame = project_cases("keel", args.workspace, prior, load(DATA/"snapshot.json"),
                                 quotas=QUOTAS, seed=SEED)
    args.output.write_text(json.dumps(dict(seed=SEED, quotas=QUOTAS, frames={"keel": frame}, cases=cases),
                                      indent=2)+"\n")


if __name__ == "__main__":
    main()
