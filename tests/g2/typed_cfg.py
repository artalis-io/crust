"""Regenerate the production CFG used by the independent, frontend-free Lean job."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--driver", type=Path, required=True)
parser.add_argument("--system", type=Path, required=True)
args = parser.parse_args()
source = HERE.parent / "g1/json-c-0.18"
with tempfile.TemporaryDirectory() as work:
    graphs = Path(work) / "graphs"
    output = subprocess.check_output([
        args.driver.resolve(), "--source", source / "arraylist.c", "--client", HERE / "client.c",
        "--contracts", HERE / "contracts.json", "-I", source, "--system", args.system,
        "--dump-dir", graphs])
    assert json.loads(output)["status"] == "verified_with_trust"
    for role in ("construct", "consume", "mutate"):
        assert (graphs / (role + ".ir")).read_bytes() == (HERE / "cfg" / (role + ".ir")).read_bytes(), role
print("Three qualified arithmetic graphs reproduced from the production translation unit")
