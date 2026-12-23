"""Private L1a review replay. Requires the reviewed L0 model bytes."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
sys.path[:0] = [str(repo / "src/contracts"), str(repo / "tests/contracts/l0")]
from lean_model import model_directory



def require(cond, detail):
    if not cond:
        raise SystemExit(detail)


def check(lean, keel):
    prior = here.parent / "l1-feasibility-2026-12-23"
    subprocess.run([sys.executable, prior / "check.py", lean, keel], check=True)
    old = here.parent / "l0-executable-2026-12-22"
    ref = json.loads((old / "comp_tlsq_grow_cap.reference.json").read_text())["model"]
    os.environ["CRUST_LEAN_MODEL_PIN"] = ref["key"] + ":" + ref["artifacts_sha256"]
    with tempfile.TemporaryDirectory() as name:
        work = Path(name).resolve()
        model = model_directory(lean, ("L0Accept",), scratch=work)
        require(model.key == ref["key"] and model.digests == ref["artifacts"], "wrong artifacts")
        print("model", model.key, "artifacts", ref["artifacts_sha256"])
        env = dict(PATH="/usr/bin:/bin", LC_ALL="C", TMPDIR=str(work),
                   LEAN_PATH=os.pathsep.join([str(model.path), str(work)]))
        names = []
        for module in ("L1", "History", "Review", "Segment", "Reduce", "Contexts", "Valuation",
                       "Link", "Witness", "Closure", "Statements"):
            src = module + ".lean"
            historical = module in ("L1", "History", "Review")
            code = ((prior if historical else here) / src).read_text()
            print("checking", src, flush=True)
            require(not re.search(r"\b(axiom|admit|sorry|native_decide|unsafe)\b", code),
                    "unapproved proof construct")
            if not historical:
                names.extend(re.findall(r"^theorem (\w+)", code, re.M))
            (work / src).write_text(code)
            output = subprocess.check_output([lean, "-o", module + ".olean", src],
                                             cwd=work, env=env, text=True)
            if module != "Statements":
                require(not output, output)
        require(output == (here / "statements.txt").read_text(), "L1a statement or axiom drift")
        deps = re.findall(r"^'CRust.ResourceCFG.L1a\.(\w+)' (.+)$", output, re.M)
        require([n for n, _ in deps] == names and len(names) == len(set(names)) == 73, "audit incomplete")
        for dep in sorted({dep for _, dep in deps}):
            require(re.fullmatch(r"does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\]", dep), dep)
            print(sum(d == dep for _, d in deps), dep)
        print(len(names), "L1a declarations checked")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
