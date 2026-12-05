"""Keel buffer-reader factory: unconditional refusal and conditional assessment.

The unmodified factory (`kl_http_body_reader_buffer`, Keel at its pinned revision)
is run through the general pipeline twice:

  * under the committed contract, where `kl_malloc` declares no alignment
    guarantee. The production factory must be REFUSED: the first typed store to
    the record has no alignment evidence (CR008). This is the production result.
  * under a hypothetical, explicitly labelled premise that `kl_malloc` returns
    storage aligned to `_Alignof(KlHttpBufReader)` (the unestablished dependency
    `crust.dependency.keel-allocator-alignment`). This run is an assessment only:
    it is never a receipt, never counted as a verified production function, and
    its result is conditional on that dependency.

Both runs also compare the factory's exit declarations with the committed
`buf_destroy` entry declarations (Lean `compose`), conditional in the same way.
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
DEPENDENCY = "crust.dependency.keel-allocator-alignment"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", required=True, type=Path, help="pinned Keel checkout")
    for name in ("driver", "lean", "system", "modules"):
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

        hypothetical = json.loads(json.dumps(contract))
        acquire, = [r for r in hypothetical if r["function"] == "kl_malloc"]
        acquire["parameter"]["alignment"] = 8
        conditional = drive(hypothetical)
        entry = {"status": conditional["status"], "reason": conditional.get("reason", "")[:200],
                 "conditional_on": DEPENDENCY + " (hypothetical: kl_malloc storage aligned to 8 bytes; unestablished)",
                 "counted": False}
        if conditional["status"] == "verified_with_trust":
            entry["graph_sha256"] = conditional["source_correspondence"]["graph_sha256"]
            entry["lean"] = conditional["witness"]["verdict"]
            graph = Path(work) / "factory.ir"
            graph.write_text(conditional["lowering"]["ir"])
            consumer = Path(work) / "destroy.ir"
            consumer.write_text(json.loads((HERE / "keel/buf_destroy.receipt.json").read_text())["lowering"]["ir"])
            (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
            composed = subprocess.run([args.lean, "--run", Path(work) / "Run.lean", "compose", graph, consumer], cwd=work,
                                      env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(args.modules)},
                                      capture_output=True, text=True, timeout=300)
            entry["compose"] = composed.stdout.strip() or composed.stderr.strip()[:200]
            if entry["compose"] != "compatible":
                failures.append("conditional exit declarations differ from buf_destroy's entry declarations")
            # Controls: a consumer premising another extent member, or a stronger alignment, is incompatible.
            text = consumer.read_text()
            controls = {"extent member len": text.replace("entry_child 3 3 nullable", "entry_child 3 2 nullable")
                                                   .replace("member 0 3 ulong 64 448", "member 0 2 ulong 64 384"),
                        "entry alignment 16": text.replace("entry_record 1 0 2 8", "entry_record 1 0 2 16")}
            entry["compose_controls"] = {}
            for name, altered in controls.items():
                assert altered != text, name
                path = Path(work) / "altered.ir"
                path.write_text(altered)
                run = subprocess.run([args.lean, "--run", Path(work) / "Run.lean", "compose", graph, path], cwd=work,
                                     env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(args.modules)},
                                     capture_output=True, text=True, timeout=300)
                entry["compose_controls"][name] = run.stdout.strip()
                if run.stdout.strip() != "incompatible":
                    failures.append(f"compose accepted the altered consumer ({name})")
        else:
            failures.append("the factory is not verified even under the hypothetical premise")
        report["conditional"] = entry
        print(f"conditional on {DEPENDENCY}: {conditional['status']} "
              f"(compose: {entry.get('compose', '-')}); not counted as production evidence")
    if args.results:
        args.results.mkdir(parents=True, exist_ok=True)
        (args.results / "factory_assessment.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if failures:
        sys.exit("; ".join(failures))


if __name__ == "__main__":
    main()
