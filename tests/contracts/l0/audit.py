"""Audit the executable model and all preceding scalar-loop proof statements."""
from pathlib import Path
import re
import subprocess
import tempfile
from lean_model import model_directory


def audit(lean, out):
    root = Path(__file__).resolve().parents[3]
    evidence = root / "ci/evidence"
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work).resolve()
        model = model_directory(lean, ("L0Accept",), scratch=scratch)
        script = scratch / "Statements.lean"

        def run(body):
            script.write_text("import L0Accept\n" + body)
            p = subprocess.run([lean, script], cwd=scratch, text=True, capture_output=True, timeout=300,
                               env=dict(LEAN_PATH=str(model.path), LC_ALL="C", PATH="/usr/bin:/bin", TMPDIR=str(scratch)))
            if p.returncode:
                raise RuntimeError((p.stderr or p.stdout)[-1500:])
            return p.stdout

        count = 0
        for folder, source, expected in (("l0-review-2026-12-21", "Audit", 42),
                                         ("l0-link-2026-12-22", "LinkAudit", 53),
                                         ("l0-general-2026-12-22", "Review", 28)):
            old = evidence / folder
            body = re.sub(r"^import .*\n", "", (old / (source + ".lean")).read_text(), flags=re.M)
            actual = run(body)
            if actual != (old / "statements.txt").read_text() or body.count("#print axioms") != expected:
                raise ValueError("historical theorem or dependency drift in " + folder)
            count += expected
        src = (root / "formal/lean/L0Accept.lean").read_text()
        names = re.findall(r"^theorem (\w+)", src, re.M)
        if "sound" not in names or "accepts" not in names:
            raise ValueError("missing executable gate")
        for path in (root / "formal/lean").glob("L0*.lean"):
            code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S))
            if re.search(r"\b(sorry|axiom|admit|native_decide)\b", code):
                raise ValueError("unapproved proof dependency in " + str(path))
        statements = run("".join(f"#check CRust.ResourceCFG.L0.{n}\n#print axioms CRust.ResourceCFG.L0.{n}\n"
                                 for n in names))
        deps = [s for s in statements.splitlines() if "axioms" in s]
        if len(deps) != len(names) or not all(re.search(
                r"(does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\])$",
                s) for s in deps):
            raise ValueError("unexpected dependencies")
        (out / "statements.txt").write_text(statements)
        return dict(historical=count, new=names, model=model.key)
