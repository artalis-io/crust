"""Pipeline rejection of graphs the native reader rejects as malformed (M4 closure; permanent).

The frozen-reference control's current-vocabulary mutations found 23 graphs that the native reader
rejects as malformed but the standalone Python correspondence checker accepts: the checker binds a
graph to its source and is not a total parser of the graph format. They are stored here
(fixtures/malformed_pipeline.json) as permanent controls. Every route that can issue verification
evidence reads a graph through a decoder before any verdict:

  * `crust verify` (native) re-reads the lowered graph through the native reader before the linked
    kernel, and `native_verified` requires every phase, the kernel's included;
  * the Python/Lean route (crust-contracts) runs the native kernel (`crust-ir`) on the lowered graph
    and requires `native-invocation-checked` before any verified status, and replays it in Lean;
  * `crust correspond --graph`, the only route that accepts an external graph, is a qualification
    instrument that issues no verification status.

For each stored graph this control requires: the native reader rejects it as malformed; and `crust
correspond` reports no verification status. The two decoders differ in one respect, blank lines: the
native reader rejects any blank line, the Lean decoder skips blank lines. So for a graph whose only
malformation is blank lines, the Lean verdict must equal its verdict on the graph with blank lines
removed, which the native reader must accept (the same program, which both engines then judge); for
every other malformation the Lean decoder must not accept it. It also records the standalone checker's own verdict, which stays outside any
route (standalone hardening is a separately tracked defense-in-depth item).
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("kernel", "crust", "lean", "modules", "clang", "audit"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
cases = json.loads((Path(__file__).resolve().parent / "fixtures/malformed_pipeline.json").read_text())
assert len(cases) == 23, "the stored malformed-graph controls changed"
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402
import allocator_correspondence as checker  # noqa: E402
from functools import cache  # noqa: E402

failures, standalone = [], {"accepted": 0, "refused": 0}
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    (folder / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
    for n, case in enumerate(cases):
        graph = case["graph"]
        reader = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=60)
        malformed = reader.returncode != 0 and "malformed or oversized textual IR" in reader.stderr
        path = folder / f"g{n}.ir"
        path.write_text(graph)
        lean = subprocess.run([opts.lean, "--run", folder / "Run.lean", "invocation", path], cwd=folder, env=env,
                              capture_output=True, text=True, timeout=600).stdout.strip()
        rows = folder / f"c{n}.json"
        rows.write_text(json.dumps(case["rows"]))
        source = ROOT / case["source"]
        includes = sum((["-I", str(ROOT / i) if not Path(i).is_absolute() else i] for i in case["includes"]), [])
        corr = subprocess.run([opts.crust, "correspond", "--function", case["function"], "--contracts", rows,
                               "--graph", path, *includes, source], capture_output=True, text=True, timeout=900)
        try:
            out = json.loads(corr.stdout)
        except ValueError:
            out = {}
        no_status = "status" not in out or out.get("status") not in ("native_verified", "verified", "verified_with_trust")
        # The standalone Python checker (recorded, not required).
        tx = Translation(opts.clang, [source], [ROOT / i if not Path(i).is_absolute() else i for i in case["includes"]],
                         [], [], scoped_admission=True)
        try:
            normalized = [normalize(r) for r in case["rows"]]
            ast, _ = tx.parse(source, opts.audit, [case["function"]], function_contracts=json.dumps(normalized).encode(),
                              literal_array_bounds=True, layout_operands=True, resource_operands=True)
            try:
                checker.check(ast, source, source.read_bytes(), case["function"], graph, normalized,
                              tx.files[str(source)], sizes=lambda t: tx.type_sizes(source, [t])[t],
                              records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                              containers=lambda r, nm, d, o, a=None: container_layout(tx, source, r, nm, d, o, a))
                standalone["accepted"] += 1
            except Exception:
                standalone["refused"] += 1
        finally:
            tx.close()
        normalized = "\n".join(line for line in graph.split("\n") if line.strip()) + "\n"
        blank_only = subprocess.run([opts.kernel], input=normalized, capture_output=True, text=True,
                                    timeout=60).stderr.find("malformed or oversized textual IR") < 0
        if blank_only:
            npath = folder / f"n{n}.ir"
            npath.write_text(normalized)
            same = subprocess.run([opts.lean, "--run", folder / "Run.lean", "invocation", npath], cwd=folder, env=env,
                                  capture_output=True, text=True, timeout=600).stdout.strip()
            lean_ok = lean == same
        else:
            lean_ok = lean != "accepted"
        ok = malformed and lean_ok and no_status
        print(f"{'ok  ' if ok else 'FAIL'} {case['case']}: reader {'malformed' if malformed else reader.returncode}, "
              f"{'(blank lines only) ' if blank_only else ''}Lean {lean or '(no verdict)'}, correspond {out.get('correspondence', out.get('status', '?'))}")
        if not ok:
            failures.append(case["case"])
    print(f"standalone Python checker on these graphs (outside every route): {standalone}")
    if failures:
        raise SystemExit(f"{len(failures)} malformed graphs reached a route without decoder rejection")
    print("all 23 malformed graphs are rejected by the native reader, which every evidence route requires; the Lean "
          "decoder rejects every one except blank-line-only variants, which it judges exactly as the normalized "
          "graph; the correspondence instrument issues no status")
