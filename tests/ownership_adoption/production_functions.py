"""Replay the committed single-function production receipts through the general pipeline.

Each case reruns `crust-contracts --admit-function` with independent Lean replay on
the exact pinned production source and the committed contract, then requires the
judgment to equal the committed receipt: status, Lean verdict, graph digest,
ownership, external effects, requirements, operands, lowering and contract digest.

These are production *function* receipts: one unmodified release body each. They
are neither production-interface callers nor complete production lifecycles.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CASES = {
    "keel-stdlib-free": {
        "project": "keel", "source": "src/allocator_default_stdlib.c", "function": "stdlib_free",
        "includes": ["include", "src"], "contract": HERE / "keel/stdlib_free.json",
        "receipt": HERE / "keel/stdlib_free.receipt.json"},
    "otto-trace-destructor": {
        "project": "otto", "source": "shared/src/sh_trace.c", "function": "trace_destructor",
        "includes": ["shared/include"], "contract": HERE / "scoped/trace_destructor.contract.json",
        "receipt": HERE / "scoped/trace_destructor.receipt.json"},
    "keel-buf-destroy": {
        "project": "keel", "source": "src/protocols/http/http_body_reader_buffer.c", "function": "buf_destroy",
        "includes": ["include", "src"], "contract": HERE / "keel/buf_destroy.json",
        "receipt": HERE / "keel/buf_destroy.receipt.json"},
    "bitnet-aligned-free": {
        "project": "bitnet", "source": "src/platform.c", "function": "bn_platform_aligned_free",
        "includes": ["include"], "contract": HERE / "scoped/bn_platform_aligned_free.contract.json",
        "receipt": HERE / "scoped/bn_platform_aligned_free.receipt.json"},
}
COMPARED = ("status", "ownership", "external_effects", "requires", "operands", "lowering", "contracts_sha256")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", required=True, choices=sorted(CASES))
    cli.add_argument("--root", required=True, type=Path, help="pinned checkout of the case's project")
    for name in ("driver", "lean", "system"):
        cli.add_argument("--" + name, required=True, type=Path)
    args = cli.parse_args()
    case = CASES[args.case]
    committed = json.loads(case["receipt"].read_text())
    source = args.root / case["source"]
    if "source_sha256" in committed:
        actual = hashlib.sha256(source.read_bytes()).hexdigest()
        if actual != committed["source_sha256"]:
            sys.exit(f"{args.case}: source digest {actual} differs from the committed receipt")
    cmd = [args.driver, "--admit-function", case["function"], "--source", source,
           "--system", args.system, "--contracts", case["contract"], "--lean", args.lean]
    for include in case["includes"]:
        cmd += ["-I", args.root / include]
    run = subprocess.run(cmd, capture_output=True, text=True)
    if run.returncode not in (0, 1, 2) or not run.stdout.strip():
        sys.exit(f"{args.case}: driver failed: {run.stderr[-2000:]}")
    receipt = json.loads(run.stdout)
    fn = case["function"]
    differences = [k for k in COMPARED if receipt.get(k) != committed.get(k)]
    # Invocation receipts carry one witness for the whole program; others key it by function.
    old = committed["witness"].get("functions", {}).get(fn, committed["witness"])
    new = receipt["witness"].get("functions", {}).get(fn, receipt["witness"])
    if old["graph_sha256"] != new["graph_sha256"]:
        differences.append("graph_sha256")
    if new.get("verdict") != "accepted":
        differences.append("lean verdict " + str(new.get("verdict")))
    print(f"{args.case}: {receipt['status']}, Lean {new.get('verdict')}, graph {new['graph_sha256'][:12]}"
          + (f"; DIFFERS in {differences}" if differences else "; identical to the committed receipt"))
    sys.exit(1 if differences else 0)


if __name__ == "__main__":
    main()
