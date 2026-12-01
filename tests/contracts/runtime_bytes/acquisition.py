"""Qualify the real constructor and destructor of the generic lifecycle in isolation."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--driver", required=True, type=Path)
parser.add_argument("--lean", required=True, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
original = (here / "provider.c").read_text()
cases = [
    ("untouched", original, True),
    ("unwritten second byte", original.replace("r->data[1] = 29;", ""), False),
    ("gap before export", original.replace("r->data[1]", "r->data[2]"), False),
    ("read-only guarantee overstated", original.replace("r->length = 2;", "r->length = 3;"), False),
    ("cleanup omitted", original.replace("        release_bytes(r);", ""), False),
]
with tempfile.TemporaryDirectory() as work:
    for label, code, accepted in cases:
        assert label == "untouched" or code != original
        source = here / "provider.c"
        if not accepted:
            source = Path(work) / "provider.c"
            source.write_text(code)
        run = subprocess.run([args.driver.resolve(), "--source", source, "--client", here / "acquire_client.c",
                              "--contracts", here / "acquire.json", "-I", here, "--lean", args.lean.resolve()],
                             capture_output=True, text=True, timeout=250)
        receipt = json.loads(run.stdout)
        if accepted:
            assert run.returncode == 0 and receipt["status"] == "verified_with_trust", receipt
            proofs = receipt["independent_witness_checking"]["functions"]
            assert set(proofs) == {"constructor", "client", "consume"}
            assert all(p["verdict"] == "accepted" for p in proofs.values())
            assert proofs["constructor"]["graph_arithmetic"]["all_cfg_arithmetic_obligations"] == "checked"
            export = receipt["public_contract"]["constructor"]
            assert export["initialized_prefix_on_success"] == {"data": "length"}
            assert export["remaining_bytes_on_success"] == [{"allocation":"data","offset":"length","minimum":0}]
            assert set(receipt["trusted"]["primitives"]) == {"allocate_bytes", "release_bytes"}
            assert receipt["public_contract"]["exclusive_methods"] == []
        else:
            assert run.returncode in (1, 2) and receipt["status"] in {"rejected", "unsupported"}, receipt
        print(label, receipt["status"], receipt.get("reason", ""), flush=True)
