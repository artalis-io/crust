"""Reevaluate the two release bodies and the preselected five-function body-audit cohort."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("driver", "lean", "system", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--workspace", type=Path, default=REPO.parent)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    def evaluate(project, relative, fn, includes, contract=None):
        root = (args.workspace / project).resolve()
        source = root / relative
        cmd = [args.driver.resolve(), "--admit-function", fn, "--source", source,
               "--system", args.system.resolve()]
        for directory in includes:
            cmd.extend(["-I", root / directory])
        if contract:
            cmd.extend(["--contracts", contract, "--lean", args.lean.resolve()])
        result = subprocess.run(cmd, text=True, capture_output=True)
        if result.returncode not in (0, 1, 2):
            raise RuntimeError(result.stderr)
        receipt = json.loads(result.stdout)
        receipt.update(source_sha256=digest(source), repository_head=subprocess.check_output(
            ["git", "-C", root, "rev-parse", "HEAD"], text=True).strip())
        return receipt

    def save(name, value):
        (args.output / name).write_text(json.dumps(value, indent=2) + "\n")

    for project, relative, fn, include in (
        ("otto", "shared/src/sh_trace.c", "trace_destructor", "shared/include"),
        ("bitnet.c", "src/platform.c", "bn_platform_aligned_free", "include"),
    ):
        result = evaluate(project, relative, fn, [include], HERE / (fn + ".contract.json"))
        save(fn + ".receipt.json", result)
        assert result["status"] == "verified_with_trust", result
        assert result["witness"]["functions"][fn]["verdict"] == "accepted"

    outcomes = []
    cases = json.loads((REPO / "docs/core-c11/holdout.json").read_text())["cases"]
    for case in cases:
        project, fn = case["project"], case["entry"]
        part = case["source_parts"][-1]
        relative = Path(part["file"])
        root = args.workspace / project
        includes = [str(d) for d in dict.fromkeys([relative.parent, Path("include"), Path("src"),
                    Path("shared/include")]) if (root / d).is_dir()]
        assert digest(root / relative) == part["file_sha256"], fn
        result = evaluate(project, relative, fn, includes)
        outcomes.append(dict(project=project, function=fn, source=str(relative), includes=includes,
                             source_sha256=result["source_sha256"], status=result["status"],
                             reason=result.get("reason"), ownership=result.get("ownership", "not_run")))
    save("holdout-admission.json", outcomes)


if __name__ == "__main__":
    main()
