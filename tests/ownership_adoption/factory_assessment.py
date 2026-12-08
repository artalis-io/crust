"""Keel buffer-reader factory at the general Keel pin: refused without an alignment contract.

The unmodified factory (`kl_http_body_reader_buffer`, Keel at the general pin,
which has no published allocator alignment contract) runs under the committed
contract, where `kl_malloc` declares no alignment guarantee. It must be REFUSED:
the first typed store to the record has no alignment evidence (CR008).

The hypothetical alignment premise this assessment used to run
(`crust.dependency.keel-allocator-alignment`) is removed: the published
contract is now bound from Keel's configured header at the `keel-alignment`
pin, by `tests/ownership_adoption/keel_alignment.py`, which also runs the
composition and its controls.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = "src/protocols/http/http_body_reader_buffer.c"
FUNCTION = "kl_http_body_reader_buffer"
PINNED = "44b4eebf3cb956ec100ca827047fcf19e50c8d7ca1d3cdc2c362e970534ed18b"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", required=True, type=Path, help="pinned Keel checkout")
    for name in ("driver", "kernel", "lean", "system", "modules", "clang", "audit"):
        cli.add_argument("--" + name, required=True, type=Path)
    cli.add_argument("--results", type=Path)
    args = cli.parse_args()
    import hashlib
    source = args.root / SOURCE
    if hashlib.sha256(source.read_bytes()).hexdigest() != PINNED:
        sys.exit("factory source differs from the pinned revision")
    contract = json.loads((HERE / "keel/buffer_factory.json").read_text())
    failures, report = [], {}
    with tempfile.TemporaryDirectory() as work:
        def drive(rows):
            path = Path(work) / "contract.json"
            path.write_text(json.dumps(rows))
            run = subprocess.run([args.driver, "--admit-function", FUNCTION, "--source", source, "--system", args.system,
                                  "--contracts", path, "--lean", args.lean, "-I", args.root / "include",
                                  "-I", args.root / "src"], capture_output=True, text=True, timeout=3600)
            try:
                return json.loads(run.stdout)
            except ValueError:
                return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}

        actual = drive(contract)
        report["unconditional"] = {"status": actual["status"], "reason": actual.get("reason", "")[:200]}
        if actual["status"] != "rejected" or not actual.get("reason", "").startswith(
                "CR008") or "typed access lacks live aligned record storage" not in actual.get("reason", ""):
            failures.append("the production factory is not refused for lack of alignment evidence")
        print(f"unconditional: {actual['status']}: {actual.get('reason', '')[:160]}")

    if args.results:
        args.results.mkdir(parents=True, exist_ok=True)
        (args.results / "factory_assessment.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if failures:
        sys.exit("; ".join(failures))


if __name__ == "__main__":
    main()
