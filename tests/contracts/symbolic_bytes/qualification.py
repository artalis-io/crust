"""Qualify byte reads, writes and initialized-prefix export on runtime index/extent."""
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
cases = [
    ("guarded-read-write", source, True),
    ("capacity-too-small", source.replace("n < 2", "n < 1"), False),
    ("write-beyond-end", source.replace("elements[index] = 41", "elements[n] = 41"), False),
    ("read-beyond-end", source.replace("(void)p->elements[index]", "(void)p->elements[n]"), False),
    ("unwritten-gap", source.replace("[(size_t)0] = 17", "[(size_t)1] = 17")
                            .replace("    p->elements[index] = 41;\n", ""), False),
    ("excess-length", source.replace("p->length = index;", "p->length = n;"), False),
    ("unsupported-mutator-length", source.replace("    (void)n;", "    p->length = n;"), False),
    ("missing-length", source.replace("    p->length = index;\n", ""), False),
]
with tempfile.TemporaryDirectory() as work:
    provider = Path(work) / "provider.c"
    command = [args.driver.resolve(), "--source", provider, "--client", root / "client.c",
               "--contracts", root / "effects.json"]
    provider.write_text(source)
    raw = subprocess.run(command, capture_output=True, text=True)
    assert raw.returncode == 2 and "independent arithmetic replay" in json.loads(raw.stdout)["reason"]
    print("unreplayed-constructor refused", flush=True)
    if args.lean:
        command.extend(["--lean", args.lean.resolve()])
        for name, program, accept in cases:
            provider.write_text(program)
            raw = subprocess.run(command, capture_output=True, text=True)
            data = json.loads(raw.stdout)
            assert (raw.returncode == 0) == accept, (name, data.get("reason"))
            if accept:
                verdict = data["independent_witness_checking"]["functions"]["constructor"]
                assert verdict["graph_arithmetic"]["all_cfg_arithmetic_obligations"] == "checked"
                assert data["public_contract"]["constructor"]["initialized_prefix_on_success"] == {"elements": "length"}
            print(name, data["status"], data.get("reason",""), flush=True)
