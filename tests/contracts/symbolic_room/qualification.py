"""Recheck a constructor postcondition over the guard's entire runtime domain."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--driver", type=Path, required=True)
parser.add_argument("--lean", type=Path)
args = parser.parse_args()
source = (root / "provider.c").read_text()
overlay = json.loads((root / "effects.json").read_text())

with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    producer = folder / "provider.c"
    contracts = folder / "contract.json"
    command = [args.driver.resolve(), "--source", producer, "--contracts", contracts,
               "--client", root / "client.c"]
    producer.write_text(source)
    contracts.write_text(json.dumps(overlay))
    result = subprocess.run(command, capture_output=True, text=True)
    assert result.returncode == 2 and "independent arithmetic replay" in json.loads(result.stdout)["reason"]
    if args.lean:
        command.extend(["--lean", args.lean.resolve()])
        for name, program, floor, accepted in [
            ("captured-request", source, 4, True),
            ("offset-at-end", source.replace("requested = n;", "requested = n + 1;"), 4, False),
            ("zero-width-at-end", source.replace("requested = n;", "requested = n + 1;"), 0, True),
            ("overclaim", source, 9, False),
        ]:
            overlay["functions"]["make_collection"]["remaining_bytes"][0]["minimum"] = floor
            contracts.write_text(json.dumps(overlay))
            producer.write_text(program)
            result = subprocess.run(command, capture_output=True, text=True)
            data = json.loads(result.stdout)
            assert (result.returncode == 0) == accepted, (name, data.get("reason"))
            if accepted:
                role = data["independent_witness_checking"]["functions"]["constructor"]
                assert role["graph_arithmetic"]["all_cfg_arithmetic_obligations"] == "checked"
                assert data["public_contract"]["constructor"]["remaining_bytes_on_success"] == [
                    {"allocation":"elements","offset":"offset","minimum":floor}]
            else:
                assert "independent" in data["reason"], (name, data["reason"])
            print(name, data["status"], flush=True)
