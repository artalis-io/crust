#!/usr/bin/env python3
"""M1.1: receipt compatibility for existing consumers.

The same pre-M1 inputs are verified by a pre-M1 build (the corrected baseline, `3a17bd6`) and by the current build,
by both routes:
- the L3c provider `feed_impl` (`fixtures/a/reader.c`);
- the E2/L3c caller `conn_feed` (`fixtures/member_write.c`), which dispatches to it through the embedded member.

Every field of each baseline receipt must be present in the current receipt with the same value. The differences
allowed are:
- additions;
- fields that vary from run to run (timings, and the scratch paths of the run).

Each addition is listed. Synthetic; not production evidence.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

parser = argparse.ArgumentParser()
for flag in ("crust", "driver", "baseline_crust", "baseline_driver", "lean", "system"):
    parser.add_argument("--" + flag.replace("_", "-"), dest=flag, required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
opts = parser.parse_args()
root = Path(__file__).resolve().parents[3]
T = root / "tests/contracts"
DS = T / "dispatch_source"
FIX = DS / "fixtures"
INCLUDES = [T / "entry_scalars/include", T / "consumed_records/include", T / "typed_instances/include",
            T / "receiver_resize/include", DS / "include"]
opts.work.mkdir(parents=True, exist_ok=True)
opts.results.mkdir(parents=True, exist_ok=True)
pool = json.loads((T / "typed_instances/interfaces.json").read_text())["pool"]
R = json.loads((T / "receiver_resize/interfaces.json").read_text())["pool_realloc"]
R5 = dict(R, parameter=dict(R["parameter"], preserves="prefix"))
REL = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
SOURCE = {"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": True, "unshared": True}
SLOTS = {"feed": 0, "destroy": 1}
ZERO = "0" * 64


def row(name, linkage, iface):
    return {"function": name, "linkage": linkage, "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": "exclusive"}], "effects": [], "result": {"scalar": True},
            "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                          nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                          exit_relations=REL, initialized="len", interface=iface),
            "inputs": [SOURCE, {"parameter": 2, "kind": "size"}]}


def contracts(label, pins):
    caller = row("conn_feed", "external", {"slots": SLOTS, "providers": pins, "factory": "reader_create"})
    caller["entry"].update(path={"steps": [{"member": "reader", "within": ["req"]}], "nullable": True},
                           accesses=[{"level": 0, "member": "cut", "access": "write"},
                                     {"level": 0, "member": "status", "access": "write"}], values=[3])
    rows = pool + [R5, row("feed_impl", "internal", {"slots": SLOTS}), caller]
    path = opts.work / ("contracts-" + hashlib.sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", opts.system]


def native(crust, function, source, path, providers=()):
    run = subprocess.run([crust, "verify", "--function", function, "--contracts", str(path), *config(),
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=3600)
    return json.loads(run.stdout)


def reference(driver, function, source, path, providers=()):
    run = subprocess.run([driver, "--source", str(source), "--admit-function", function, "--contracts", str(path),
                          "--lean", opts.lean, *config(), *sum((["--provider", p] for p in providers), [])],
                         capture_output=True, text=True, timeout=7200)
    return json.loads(run.stdout.strip().splitlines()[-1])


VARYING = ("seconds", "elapsed", "duration", "timing", "time_", "_ms", "scratch", "tmp", "phases")
# The build's own identity: the executable, the audit plugin and the Lean model it carries. These identify the
# build that produced a receipt, so they differ between any two builds; they are listed, not compared.
BUILD = ("/engine_qualification/executable_sha256", "/audit_sha256", "/witness/lean_model/", "/witness/model_sha256")


def varying(path):
    return any(v in path.lower() for v in VARYING)


def build_identity(path):
    return any(path == b or path.startswith(b) for b in BUILD)


def compare(base, cur, path=""):
    """(missing or changed, added) key paths of base against cur."""
    bad, added = [], []
    if isinstance(base, dict) and isinstance(cur, dict):
        for k in base:
            if k not in cur:
                bad.append(path + "/" + k + " (missing)")
            else:
                b, a = compare(base[k], cur[k], path + "/" + k)
                bad += b
                added += a
        added += [path + "/" + k for k in cur if k not in base]
    elif isinstance(base, list) and isinstance(cur, list) and len(base) == len(cur) and \
            all(isinstance(x, dict) for x in base + cur):
        for i, (x, y) in enumerate(zip(base, cur)):
            b, a = compare(x, y, path + "[%d]" % i)
            bad += b
            added += a
    elif base != cur and not varying(path):
        bad.append(path + (" (build identity)" if build_identity(path) else " (changed)"))
    return bad, added


A = FIX / "a/reader.c"
failures = []
report = {}
for route, run in (("native", native), ("reference", reference)):
    crusts = (opts.crust, opts.baseline_crust) if route == "native" else (opts.driver, opts.baseline_driver)
    out = {}
    for which, tool in zip(("current", "baseline"), crusts):
        zero = contracts("zero", [dict(id=0, function="feed_impl", linkage="internal", source_sha256=ZERO,
                                       graph_sha256=ZERO, contract_sha256=ZERO)])
        prov = run(tool, "feed_impl", A, zero)
        src = prov.get("source_sha256") or (prov.get("source_correspondence") or {}).get("source_sha256")
        graph = prov.get("graph_sha256") or (prov.get("source_correspondence") or {}).get("graph_sha256")
        pin = dict(id=0, function="feed_impl", linkage="internal", source_sha256=src, graph_sha256=graph,
                   contract_sha256=prov.get("effective_contracts_sha256"))
        caller = run(tool, "conn_feed", FIX / "member_write.c", contracts("pinned", [pin]), ["0=%s" % A])
        out[which] = {"provider feed_impl": prov, "caller conn_feed": caller}
    for name in out["baseline"]:
        base, cur = out["baseline"][name], out["current"][name]
        diffs, added = compare(base, cur)
        build = [d for d in diffs if d.endswith("(build identity)")]
        bad = [d for d in diffs if not d.endswith("(build identity)")]

        def leaves(x):
            return sum(leaves(v) for v in x.values()) if isinstance(x, dict) else \
                sum(leaves(v) for v in x) if isinstance(x, list) else 1
        ok = base.get("status") == cur.get("status") and base.get("status") in ("native_verified",
                                                                                 "verified_with_trust") and not bad
        print(("ok   " if ok else "FAIL ") + "%s, %s: status %s in both; %d baseline values, every one unchanged but %d "
              "build-identity digests; added: %s%s" % (
                  route, name, cur.get("status"), leaves(base), len(build),
                  sorted(set(re.sub(r"\[\d+\]", "[]", a) for a in added)),
                  "" if ok else "; differs: " + "; ".join(bad[:8])))
        if not ok:
            failures.append(route + " " + name)
        report["%s %s" % (route, name)] = dict(status=cur.get("status"), differs=bad, build_identity=build, added=added)
(opts.results / "receipts.json").write_text(json.dumps(report, indent=1, sort_keys=True))
print("%d/%d receipts compatible" % (len(report) - len(failures), len(report)))
sys.exit(1 if failures else 0)
