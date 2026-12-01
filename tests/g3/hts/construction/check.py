"""Probe whether the pinned HTSlib acquisition composes with the acquired view contract."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--driver", type=Path, required=True)
parser.add_argument("--system", type=Path, required=True)
args = parser.parse_args()
spec = json.loads((here.parent / "contract.json").read_text())
spec["entry"] = "run_constructed"
# Try the existing entry contract. This input deliberately requests facts about
# initialized storage which a zero-argument entry would have to establish.
with tempfile.TemporaryDirectory() as work:
    contract = Path(work) / "contract.json"
    contract.write_text(json.dumps(spec))
    source = here.parent / "upstream/kstring.h"
    run = subprocess.run([args.driver.resolve(), "--source", source,
                          "--client", here / "client.c", "--contracts", contract,
                          "-I", source.parent, "--system", args.system],
                         capture_output=True, text=True, timeout=90)
    report = json.loads(run.stdout)
    print(json.dumps(report, sort_keys=True))
    if run.returncode != 2 or report != {
        "status": "unsupported",
        "reason": "missing function definition or primitive contract: malloc",
    }:
        raise RuntimeError("inspect the acquisition and review its evidence before changing the expectation")
