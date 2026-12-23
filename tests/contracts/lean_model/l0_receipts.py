"""L0 v1 lookup and refusal controls. Does not report differing bytes as reproduction."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "src/contracts"))
import lean_model as lm

archive = ROOT / "ci/evidence/l0-executable-2026-12-22"
release = archive / "release/l0"
name = "comp_tlsq_grow_cap.reference.json"


def check(label, ok):
    if not ok:
        raise SystemExit("FAILED " + label)
    print("passed", label, flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", required=True, type=Path)
    args = parser.parse_args()
    lean = args.lean.resolve()
    raw = json.loads((release / name).read_text())
    for path in (archive / name, release / name, release / "synthetic.reference.json"):
        receipt = json.loads(path.read_text())
        check(str(path.relative_to(archive)), lm._l0_v1_model(receipt, None) == receipt["model"])

    def refused(label, obj):
        result = lm.reproduce_receipt(lean, obj)
        check(label, len(result) == 1 and result[0]["status"] == "inconsistent")

    refused("missing provenance", {k: v for k, v in raw.items() if k != "model"})
    refused("arbitrary envelope", {"model": raw["model"]})
    refused("bare model", raw["model"])
    refused("mixed schema", dict(raw, lean_model=raw["model"]))
    refused("wrong graph version", dict(raw, graph=raw["graph"].replace("l0 1 ", "l0 2 ")))
    refused("changed function", dict(raw, function="other"))
    refused("changed source", dict(raw, source_sha256="0" * 64))
    refused("modified provenance", dict(raw, model=dict(raw["model"], artifacts_sha256="0" * 64)))
    refused("wrong model key", dict(raw, model=dict(raw["model"], key="0" * 64)))
    refused("wrong root", dict(raw, model=dict(raw["model"], modules=raw["model"]["modules"][:-1])))
    refused("other genuine build", dict(raw, model=json.loads((archive / name).read_text())["model"]))
    changed = copy.deepcopy(raw)
    model = changed["model"]
    model["artifacts"]["ResourceCFG.olean"] = "0" * 64
    model["artifacts_sha256"] = lm.artifact_digest(model["artifacts"])
    refused("coordinated artifact substitution", changed)
    historical = ROOT / "tests/contracts/allocator_instances/receipts/keel/acquire_pair.receipt.json"
    check("pre-cache receipt", lm.reproduce_receipt(lean, json.loads(historical.read_text())) ==
          [lm.reproduce(lean, None)])
    check("linked and direct historical keys", list(lm._find_models(
        {"a": {"linked_lean_model": raw["model"]}, "b": {"lean_model": raw["model"]}})) == [raw["model"]] * 2)

    cmd = [sys.executable, "-B", lm.__file__, "--lean", lean, "reproduce"]
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "duplicate.json"
        path.write_text('{"status":"shadow",' + (release / name).read_text()[1:])
        result = subprocess.run([*cmd, path], capture_output=True, text=True)
        check("duplicate key", result.returncode == 2 and "duplicate receipt key" in result.stderr)

    # Real compilation, once. Compare the CLI decision with the recorded bytes.
    proc = subprocess.run([*cmd, release / name], text=True, stdout=subprocess.PIPE)
    result, = json.loads(proc.stdout)
    local = result["local"]
    fields = {k: local[k] == raw["model"][k] for k in ("key", "toolchain", "modules", "artifacts")}
    same = all(fields.values())
    check("raw CLI enforces byte comparison", result["fields"] == fields and
          result["status"] == ("reproduced" if same else "differs") and proc.returncode == int(not same))
    print("private build", result["status"], local["artifacts"]["ResourceCFG.olean"])


if __name__ == "__main__":
    main()
