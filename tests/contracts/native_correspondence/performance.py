"""N3 performance: the native route with and without independent correspondence.

Runs the same fixtures through an N2 `crust` (no correspondence) and the N3
`crust`, and reports, per fixture:

- medians of wall time and peak resident memory (`/usr/bin/time -l`, macOS);
- the N3 receipt's phase timings, including `correspondence_parse` (the
  separate parse, layout and declaration facts) and `correspondence_check`
  (event extraction, the graph reader, comparison and binding).

Measurement only: no threshold is asserted.
"""
import argparse
import json
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--n2", required=True, type=Path)
cli.add_argument("--n3", required=True, type=Path)
cli.add_argument("--runs", type=int, default=5)
cli.add_argument("--keel", type=Path)
cli.add_argument("--system", type=Path)
cli.add_argument("--out", required=True, type=Path)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tests/contracts/native_correspondence"))
import cases  # noqa: E402

wanted = {"typed_instances pool_mixed", "owned_fields acquire_release", "consumed_records pool_destroy",
          "exported_records pool_factory", "exported_records arena_factory"}
fixtures = list({c.label: c for c in reversed(list(cases.cases())) if c.label in wanted}.values())
if opts.keel:
    adoption = ROOT / "tests/ownership_adoption/keel"
    fixtures.append(cases.Case("keel buf_destroy", "keel", opts.keel / "src/protocols/http/http_body_reader_buffer.c",
                               "buf_destroy", json.loads((adoption / "buf_destroy.json").read_text()),
                               [opts.keel / "include", opts.keel / "src"]))


def run(binary, case, work):
    rows = Path(work) / "rows.json"
    rows.write_text(json.dumps(case.rows))
    args = [str(binary), "verify", "--function", case.function, "--contracts", str(rows)]
    for i in case.includes:
        args += ["-I", str(i)]
    if case.suite == "keel" and opts.system:
        args += ["--system", str(opts.system)]
    process = subprocess.run(["/usr/bin/time", "-l", *args, str(case.source)], capture_output=True, text=True)
    receipt = json.loads(process.stdout)
    wall = float(re.search(r"([\d.]+) real", process.stderr).group(1))
    peak = int(re.search(r"(\d+)\s+maximum resident set size", process.stderr).group(1)) / 1e6
    return receipt, wall, peak


report = {}
with tempfile.TemporaryDirectory() as work:
    for case in fixtures:
        row = {}
        for label, binary in (("n2", opts.n2), ("n3", opts.n3)):
            samples = [run(binary, case, work) for _ in range(opts.runs)]
            phases = {}
            for receipt, _, _ in samples:
                for k, v in receipt.get("timings_ms", {}).items():
                    phases.setdefault(k, []).append(v)
            row[label] = {"status": samples[0][0].get("status"),
                          "wall_s": statistics.median(s[1] for s in samples),
                          "peak_mb": statistics.median(s[2] for s in samples),
                          "phases_ms": {k: round(statistics.median(v), 2) for k, v in phases.items()}}
        row["increment_s"] = round(row["n3"]["wall_s"] - row["n2"]["wall_s"], 3)
        report[case.label] = row
        print(case.label, json.dumps({k: (v if k == "increment_s" else {x: v[x] for x in ("status", "wall_s", "peak_mb")})
                                      for k, v in row.items()}))
opts.out.write_text(json.dumps(report, indent=1))
