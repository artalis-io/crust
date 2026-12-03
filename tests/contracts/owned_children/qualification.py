"""Qualify the tracked lifecycle and an additional caller under the same internal definition."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("driver", "lean", "results"):
    cli.add_argument("--"+flag, required=True,type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
opts.results.mkdir(parents=True,exist_ok=True)
source = here / "two_children.c"

def check(source, target, overlay, result_name, expected=None):
    cmd = [opts.driver,"--source",source,"--admit-function",target,"--contracts",overlay,"--lean",opts.lean]
    if expected is not None:
        cmd.extend(["--expect-return",str(expected)])
    process = subprocess.run(cmd,text=True,capture_output=True)
    receipt = json.loads(process.stdout)
    assert process.returncode == 0, (target,receipt,process.stderr)
    assert receipt["witness"]["verdict"] == "accepted"
    if expected is None:
        assert receipt["status"] == "verified_provider" and receipt["witness"]["entry_satisfiable"]
    else:
        assert receipt["ownership"] == "native-invocation-checked"
        assert receipt["caller_discharge"] == "checked_at_every_reachable_call"
        assert receipt["modular_application"]["all_returns"] == expected
        assert receipt["source_correspondence"]["feasible_source_paths"] == 4
    (opts.results/(result_name+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt["witness"]

provider = check(source,"release_first",here/"provider.json","provider")
tracked = check(source,"lifecycle",here/"caller.json","tracked",0)
with tempfile.TemporaryDirectory() as work:
    additional = Path(work)/"combined.c"
    additional.write_bytes(source.read_bytes()+b"\n"+(here/"second_caller.inc").read_bytes())
    rows = json.loads((here/"caller.json").read_bytes())
    rows[-1]["function"] = "reversed_lifecycle"
    overlay = Path(work)/"second.json"
    overlay.write_text(json.dumps(rows))
    separate = check(additional,"reversed_lifecycle",overlay,"additional",0)
for application in [tracked,separate]:
    assert application["graph_sha256"] == provider["graph_sha256"]
    assert application["certificate"].startswith(provider["certificate"])
    assert hashlib.sha256(provider["certificate"].encode()).hexdigest() == provider["certificate_sha256"]
print("Standalone certificate and both modular callers independently replayed.")
