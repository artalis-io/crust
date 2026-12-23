"""Private L1 review replay. Requires the reviewed L0 model bytes."""
import hashlib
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
from audit import audit


def require(cond, detail):
    if not cond:
        raise SystemExit(detail)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(lean, keel):
    pin = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"
    source = "src/protocols/http/http_response.c"

    def read(path):
        return subprocess.check_output(["git", "-C", keel, "show", pin + ":" + path])

    tu = read(source)
    body = b"\n".join(tu.splitlines()[174:191])
    benchmark = repo / "tests/ownership_adoption/generality"
    correction = json.loads((benchmark / "corrections.json").read_text())["corrections"][0]
    reg = json.loads((benchmark / "registration.json").read_text())
    require(reg["keel_revision"] == pin and reg["unit"] == source and reg["unit_sha256"] == sha(tu),
            "translation unit drift")
    require(all(sha(read(path)) == digest for path, digest in reg["headers"].items()), "header drift")
    rows = reg["functions"]
    row, = [x for x in rows if x.get("function") == "hdr_append"]
    require(correction["function"] == row["function"] and
            sha(body) == row["body_sha256"] == correction["body_sha256"] and
            row["property"] == correction["original_property"], "registered target drift")
    print("Keel", pin, "TU", sha(tu), "body", sha(body))
    print("allocator.h", sha(read("include/keel/allocator.h")))
    old = here.parent / "l0-executable-2026-12-22"
    ref = json.loads((old / "comp_tlsq_grow_cap.reference.json").read_text())["model"]
    os.environ["CRUST_LEAN_MODEL_PIN"] = ref["key"] + ":" + ref["artifacts_sha256"]
    with tempfile.TemporaryDirectory() as name:
        work = Path(name).resolve()
        result = audit(lean, work)
        require((work / "statements.txt").read_bytes() == (old / "statements.txt").read_bytes(),
                "L0 executable theorem drift")
        print("historical declarations and axioms matched", result["historical"], "+", len(result["new"]))
        model = model_directory(lean, ("L0Accept",), scratch=work)
        require(model.key == ref["key"] and model.digests == ref["artifacts"], "wrong artifacts")
        print("model", model.key, "artifacts", ref["artifacts_sha256"])
        env = dict(PATH="/usr/bin:/bin", LC_ALL="C", TMPDIR=str(work),
                   LEAN_PATH=os.pathsep.join([str(model.path), str(work)]))
        names = []
        for module in ("L1", "History", "Review", "Audit"):
            src = module + ".lean"
            code = (here / src).read_text()
            require(not re.search(r"\b(axiom|admit|sorry|native_decide|unsafe)\b", code),
                    "unapproved proof construct")
            names.extend(re.findall(r"^theorem (\w+)", code, re.M))
            (work / src).write_text(code)
            output = subprocess.check_output([lean, "-o", module + ".olean", src],
                                             cwd=work, env=env, text=True)
            if module != "Audit":
                require(not output, output)
        require(output == (here / "statements.txt").read_text(), "L1 statement or axiom drift")
        deps = re.findall(r"^'CRust.ResourceCFG.L1\.(\w+)' (.+)$", output, re.M)
        require([n for n, _ in deps] == names and len(names) == len(set(names)) == 58, "audit incomplete")
        for dep in sorted({dep for _, dep in deps}):
            require(re.fullmatch(r"does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\]", dep), dep)
            print(sum(d == dep for _, d in deps), dep)
        print(len(names), "L1 declarations checked")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
