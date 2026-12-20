#!/usr/bin/env python3
"""Generality exercise (registration 2219098): run one registered function's contract through both routes.

Runs the frozen native route (`crust verify`) and the reference route (`crust-contracts --admit-function` with Lean
replay) on the unmodified, pinned `src/protocols/http/http_response.c`, records both complete outputs, their
machine runtimes and agreement, and appends a line to the attempt timeline. It classifies nothing: the
classification is recorded by hand against the registered property.

    attempt.py --root KEEL --crust CRUST --driver DRIVER --lean LEAN --system SDKINC \
               --out DIR --function NAME --contract FILE [--provider ID=SOURCE ...] --tag prep|revision
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REG = json.loads((HERE / "registration.json").read_text())
UNIT = REG["unit"]

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "crust", "driver", "lean", "system", "out", "contract"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--function", required=True)
cli.add_argument("--tag", required=True, choices=("prep", "revision"))
cli.add_argument("--provider", action="append", default=[])
o = cli.parse_args()

entry = next((f for f in REG["functions"] if f["function"] == o.function), None)
if not entry:
    sys.exit("not a registered function: " + o.function)
root = o.root.resolve()
source = root / UNIT
head = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"],
                       capture_output=True, text=True).stdout.strip()
if head != REG["keel_revision"] or dirty or hashlib.sha256(source.read_bytes()).hexdigest() != REG["unit_sha256"]:
    sys.exit("Keel is not the registered, unmodified revision")
make = subprocess.run(["make", "-C", str(root), "alloc-alignment"], capture_output=True, text=True, timeout=600)
m = re.search(r"configured include directory[^:]*: (\S+)", make.stdout)
configured = root / m.group(1)
if hashlib.sha256((configured / "keel/alloc_config.h").read_bytes()).hexdigest() != REG["configured_header_sha256"]:
    sys.exit("configured allocation header differs from the registration")
includes = [configured, root / "include", root / "src", root / "src/protocols/http", root / "src/protocols/http2",
            root / "vendor/llhttp"]
inc = sum((["-I", str(i)] for i in includes), []) + ["--system", str(o.system)]
prov = sum((["--provider", p] for p in o.provider), [])

o.out.mkdir(parents=True, exist_ok=True)
stem = "%s-%s" % (o.tag, o.function)
contract = o.contract.read_bytes()
(o.out / (stem + ".contract.json")).write_bytes(contract)


def run(cmd, timeout):
    t = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out, err, rc = p.stdout, p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        out, err, rc = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), "timeout", -9
    return out, err, rc, round(time.monotonic() - t, 2)


nout, nerr, nrc, nsec = run([str(o.crust), "verify", "--function", o.function, "--contracts", str(o.contract), *inc,
                             *prov, str(source)], 3600)
rout, rerr, rrc, rsec = run([str(o.driver), "--source", str(source), "--admit-function", o.function, "--contracts",
                             str(o.contract), "--lean", str(o.lean), *inc, *prov], 7200)
(o.out / (stem + ".native.stdout")).write_text(nout)
(o.out / (stem + ".native.stderr")).write_text(nerr)
(o.out / (stem + ".reference.stdout")).write_text(rout)
(o.out / (stem + ".reference.stderr")).write_text(rerr)


def parse(text, last=False):
    try:
        return json.loads(text.strip().splitlines()[-1] if last else text)
    except (ValueError, IndexError):
        return {}


n, r = parse(nout), parse(rout, last=True)
summary = {
    "function": o.function, "attempt": entry["attempt"], "category": entry["category"], "tag": o.tag,
    "contract_sha256": hashlib.sha256(contract).hexdigest(), "contract_bytes": len(json.dumps(json.loads(contract),
                                                                                          separators=(",", ":"))),
    "contract_rows": len(json.loads(contract)),
    "native": {"status": n.get("status"), "reason": n.get("reason"), "rc": nrc, "seconds": nsec,
               "graph_sha256": n.get("graph_sha256"), "kernel_graph_sha256": n.get("kernel_graph_sha256"),
               "trusted_premises": n.get("trusted_premises"), "stderr_tail": nerr[-600:] if not n else ""},
    "reference": {"status": r.get("status"), "reason": r.get("reason") or r.get("refusal"),
                  "lean": (r.get("lean") or {}).get("verdict") if isinstance(r.get("lean"), dict) else r.get("lean"),
                  "rc": rrc, "seconds": rsec,
                  "graph_sha256": (r.get("source_correspondence") or {}).get("graph_sha256"),
                  "kernel_graph_sha256": r.get("kernel_graph_sha256"), "requires": r.get("requires"),
                  "stderr_tail": rerr[-600:] if not r else ""},
}
summary["agree"] = bool(n.get("graph_sha256")) and summary["native"]["graph_sha256"] == summary["reference"][
    "graph_sha256"] and summary["native"]["kernel_graph_sha256"] == summary["reference"]["kernel_graph_sha256"] and \
    n.get("trusted_premises") == r.get("requires")
(o.out / (stem + ".summary.json")).write_text(json.dumps(summary, indent=1))
print(json.dumps({k: summary[k] for k in ("function", "tag", "agree")} | {
    "native": {k: summary["native"][k] for k in ("status", "reason", "seconds")},
    "reference": {k: summary["reference"][k] for k in ("status", "reason", "lean", "seconds")}})[:1500])
