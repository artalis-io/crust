"""Check source certificates, closed execution, and rejection of forged void results."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("driver", "kernel", "lean", "modules", "results"):
    parser.add_argument("--"+name, type=Path, required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
args.results.mkdir(parents=True, exist_ok=True)
contracts = json.loads((here/"void.json").read_bytes())
with tempfile.TemporaryDirectory() as work:
    standalone = Path(work)/"provider.json"
    standalone.write_text(json.dumps(contracts[1:]))
    def verify(function, overlay, extra=()):
        cmd = [args.driver,"--source",here/"void.c","--contracts",overlay,
               "--admit-function",function,"--lean",args.lean,*extra]
        receipt = json.loads(subprocess.check_output(cmd))
        (args.results/(function+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
        return receipt

    provider = verify("assign",standalone)
    caller = verify("lifecycle",here/"void.json",["--expect-return","0"])
    assert provider["witness"]["entry_satisfiable"]
    assert provider["witness"]["verdict"] == caller["modular_application"]["verdict"] == "accepted"
    assert caller["modular_application"]["graph_sha256"] == provider["witness"]["graph_sha256"]
    assert caller["modular_application"]["all_returns"] == 0
    assert caller["caller_discharge"] == "checked_at_every_reachable_call"
    assert caller["ownership"] == "native-invocation-checked"

    graph = caller["lowering"]["ir"]
    # Forge a result in the callee, or consume the void call as a definition.
    for original, change in [("11 0 @10\n  return\n","11 0 @10\n  return_value 11 0\n"),
                             ("not_equal_int 5 9 ", "not_equal_int 5 6 ")]:
        assert graph.count(original) == 1
        altered = graph.replace(original,change)
        assert subprocess.run([args.kernel,"--dump"],input=altered,text=True,
                              capture_output=True).returncode != 0
        test = Path(work)/"Corruption.lean"
        test.write_text("import ResourceCFG\nopen CRust.ResourceCFG\n#guard (decodeFunctionGraph "
                        +json.dumps(altered)+").isNone\n")
        subprocess.run([args.lean,test],env=dict(os.environ,LEAN_PATH=str(args.modules)),check=True)
