"""Compare declaration effects and independently replay both provider graphs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission")]
from witness import replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("frontend", "driver", "kernel", "lean"):
        parser.add_argument("--"+name, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "provider.c"
        annotated = (HERE / "mixed.c").read_text()
        # This controlled fixture uses four object-like annotations, all erased
        # by the production header. Keep the line numbering for the comparison.
        source.write_text(re.sub(r'CR_(?:TRUST_DESTROY|OWN|BORROW|VERIFIED) ', '',
                                 annotated.replace('#include "crust.h"', '')))
        inline, = json.loads(subprocess.check_output([args.frontend, "dump-ir", HERE / "mixed.c"]))
        result = json.loads(subprocess.check_output([args.driver, "--admit-function", "release_pair",
                            "--source", source, "--contracts", HERE / "mixed.json", "--lean", args.lean]))
        external = result["lowering"]
        assert inline["status"] == result["status"] == "verified_with_trust"
        for key in ("entry_contract", "trust", "ir"):
            assert inline[key] == external[key], key
        graph = inline["ir"]
        proof = replay(args.lean.resolve(), args.kernel.resolve(),
                       {"inline": {"ir":graph,"ir_sha256":hashlib.sha256(graph.encode()).hexdigest()}})
        assert proof["functions"]["inline"]["verdict"] == result["witness"]["functions"]["release_pair"]["verdict"] == "accepted"
        print("Matched declaration contracts, framed loans, trust inventory, conditional CFG and Lean replay.")


if __name__ == "__main__":
    main()
