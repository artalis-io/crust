"""The same valid ownership witness can carry an unproved replacement size."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from resource_mutation import BASE, EDGE, ROOT
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src/contracts"))
from lean_model import model_directory  # noqa: E402

parser = argparse.ArgumentParser()
parser.add_argument("--lean", required=True, type=Path)
parser.add_argument("--kernel", required=True, type=Path)
args = parser.parse_args()
lean, kernel = args.lean.resolve(), args.kernel.resolve()
model = ROOT / "formal/lean"

with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    env = dict(os.environ, LEAN_PATH=str(model_directory(lean, scratch=folder, formal=model)))
    entry = folder / "Run.lean"
    entry.write_text("import ResourceCFG\n")
    # Symbol 6 is requested. Symbol 5 describes the entry allocation.
    known = BASE.replace("extent_relation", "size_bits 32\nextent_literal 6 8\nextent_relation")
    rewritten = known.replace(EDGE, "extent_set 6 4 @1\n" + EDGE.replace("0 6 @", "0 4 @"))
    rewritten = rewritten.replace("block 2\n", "block 2\nextent_set 5 4 @4\n")
    # Request metadata slot 4 before the write to it. Its entry value is symbol 5.
    earlier = known.replace(EDGE, EDGE.replace("0 6 @", "0 4 @")).replace("extent_set 6 4 @3", "extent_set 5 4 @3")
    for label, graph, expect in [
        ("direct", known, True), ("missing", BASE, False),
        ("unrelated", known.replace("extent_literal 6", "extent_literal 5"), False),
        ("after-store", rewritten, True), ("before-store", earlier, False),
        ("initialized-constructor", (ROOT / "tests/differential/cfg/initialize.ir").read_text(), True),
    ]:
        program, witness = folder / "graph", folder / "proof"
        program.write_text(graph)
        witness.write_bytes(subprocess.check_output([kernel, "--witness"], input=graph.encode()))
        run = subprocess.run([lean, "--run", entry, "admit-extents", program, witness],
                             cwd=folder, env=env, capture_output=True, text=True)
        assert (run.returncode, run.stdout.strip()) == ((0, "accepted") if expect else (2, "unsupported")), (label, run)
print("Six allocation-extent binding judgments matched")
