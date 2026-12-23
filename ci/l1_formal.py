"""Platform-local kernel check of the signed L1 evidence. No artifact reproduction claim."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "tests/contracts/l0")]
from audit import audit
from lean_model import model_directory


def check(lean):
    folder = ROOT / "ci/evidence/l1-feasibility-2026-12-23"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        result = audit(lean, work)
        old = ROOT / "ci/evidence/l0-executable-2026-12-22/statements.txt"
        if (work / "statements.txt").read_bytes() != old.read_bytes():
            raise SystemExit("L0 theorem or axiom drift")
        model = model_directory(lean, ("L0Accept",), scratch=work)
        if result["model"] != model.key:
            raise SystemExit("model identity changed during audit")
        print(result)
        env = dict(PATH="/usr/bin:/bin", LC_ALL="C", TMPDIR=str(work),
                   LEAN_PATH=os.pathsep.join([str(model.path), str(work)]))
        linkage = folder.parent / "l1a-linkage-2026-12-23"
        baseline = ("L1", "History", "Review", "Audit")
        extension = ("Segment", "Reduce", "Contexts", "Valuation", "Link", "Witness", "Closure", "Statements")
        for module in baseline + extension:
            evidence = folder if module in baseline else linkage
            src = module + ".lean"
            (work / src).write_bytes((evidence / src).read_bytes())
            cmd = [lean, "-o", module + ".olean", src]
            out = subprocess.check_output(cmd, cwd=work, env=env)
            expected = (evidence / "statements.txt").read_bytes() if module in ("Audit", "Statements") else b""
            if out != expected:
                sys.stderr.buffer.write(out)
                raise SystemExit(f"{module} diagnostics or statement drift")
        print("129 prior, 58 L1 and 73 L1a theorem statements and dependencies matched")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
