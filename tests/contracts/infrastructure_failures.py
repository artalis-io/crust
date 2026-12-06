"""Infrastructure failures are never verification verdicts.

`crust-contracts` reports a semantic rejection as status `rejected` with exit
status 1, and nothing else may produce either. A failure to establish the Lean
model or toolchain identity (`ModelIdentityError`), or any other unexpected
internal failure, reached no judgment: it must be reported as `unsupported`
(exit status 2) with the failure class recorded.

Controls, each against the real configured driver:

  * a consumed-record provider that verifies (`verified_with_trust`, exit 0);
  * the same provider when the Lean model identity cannot be established
    (an invalid model mode; a malformed artifact pin): `unsupported`,
    `failure: infrastructure`, exit 2, after the native kernel has accepted;
  * a factory with a real defect: still `rejected`, exit 1;
  * in-process, arbitrary unexpected exceptions raised inside verification:
    `unsupported`, `failure: internal`, exit 2.
"""
import argparse
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "kernel", "driver", "lean"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
root = Path(__file__).resolve().parents[2]
fixtures = root / "tests/contracts/exported_records/fixtures"
shared = root / "tests/contracts/typed_instances"
interfaces = json.loads((shared / "interfaces.json").read_text())

POOL_IN = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
               nullable=True, extent="cap")
POOL_OUT = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
                descriptor="alloc", owned="data", extent="cap")


def rows(name, consumer=None, producer=None):
    out = json.loads(json.dumps(interfaces["pool"]))
    acquire, = [r for r in out if r["effect"] == "allocator_acquire"]
    acquire["parameter"]["alignment"] = 16
    if producer is not None:
        out.append({"function": "pool_valid", "linkage": "internal", "effect": "descriptor_query",
                    "evidence": "definition", "parameter": {"descriptor": 0}})
        out.append({"function": name, "linkage": "external", "effect": "exported_record", "evidence": "definition",
                    "parameter": producer})
    else:
        out.append({"function": name, "linkage": "external", "evidence": "definition",
                    "permissions": [{"parameter": 0, "permission": "owned"}], "effects": [{"consume": 0}],
                    "result": {"void": True}, "entry": consumer})
    return out


def drive(work, name, contract, extra_env=None):
    path = Path(work) / (name + ".json")
    path.write_text(json.dumps(contract))
    env = dict(os.environ)
    env.update(extra_env or {})
    run = subprocess.run([opts.driver, "--source", fixtures / (name + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, "-I", fixtures.parent / "include",
                          "-I", shared / "include"], capture_output=True, text=True, timeout=3600, env=env)
    try:
        receipt = json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        receipt = {"status": "<no receipt>", "reason": (run.stderr or run.stdout)[-300:]}
    return run.returncode, receipt


failed = []


def expect(label, ok, detail):
    print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(detail)[:300]}")
    if not ok:
        failed.append(label)


with tempfile.TemporaryDirectory() as work:
    consumer = rows("pool_dispose", consumer=POOL_IN)
    code, receipt = drive(work, "pool_dispose", consumer)
    expect("verifying provider", code == 0 and receipt.get("status") == "verified_with_trust",
           {"exit": code, "status": receipt.get("status")})
    for label, env in (("invalid Lean model mode", {"CRUST_LEAN_MODEL_MODE": "invalid"}),
                       ("malformed Lean model pin", {"CRUST_LEAN_MODEL_PIN": "malformed"})):
        code, receipt = drive(work, "pool_dispose", consumer, env)
        expect(label, code == 2 and receipt.get("status") == "unsupported" and
               receipt.get("failure") == "infrastructure",
               {"exit": code, "status": receipt.get("status"), "failure": receipt.get("failure"),
                "reason": receipt.get("reason", "")[:120]})
    code, receipt = drive(work, "wrong_cleanup_size", rows("wrong_cleanup_size", producer=POOL_OUT))
    expect("real defect is still rejected", code == 1 and receipt.get("status") == "rejected",
           {"exit": code, "status": receipt.get("status"), "reason": receipt.get("reason", "")[:120]})

# In process: arbitrary unexpected failures inside verification are never verdicts.
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
import check  # noqa: E402

for error in (RuntimeError("injected"), AssertionError("injected"), ZeroDivisionError("injected"),
              NotImplementedError("injected")):
    def fail(*args, error=error, **kwargs):
        raise error
    original = check.Translation
    check.Translation = fail
    sys.argv = ["crust-contracts", "--clang", str(opts.clang), "--kernel", str(opts.kernel), "--audit", str(opts.audit),
                "--source", str(fixtures / "pool_dispose.c"), "--admit-function", "pool_dispose"]
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            code = check.main()
    finally:
        check.Translation = original
    receipt = json.loads(out.getvalue().strip().splitlines()[-1])
    expect(f"injected {type(error).__name__}", code == 2 and receipt.get("status") == "unsupported" and
           receipt.get("failure") == "internal", {"exit": code, "status": receipt.get("status"),
                                                   "failure": receipt.get("failure")})

if failed:
    raise SystemExit(f"{len(failed)} infrastructure-failure controls failed: " + ", ".join(failed))
print("infrastructure failures are never reported as verification verdicts")
