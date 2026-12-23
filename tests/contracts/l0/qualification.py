"""Checked doubling at the Keel alignment pin. No change to the response benchmark."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / "src/contracts"))
from l0 import replay, verify
from audit import audit

cli = argparse.ArgumentParser(description=__doc__)
for name in ("crust", "clang", "audit", "lean", "keel", "system", "results"):
    cli.add_argument("--" + name, type=Path, required=True)
o = cli.parse_args()
out = o.results
out.mkdir(parents=True, exist_ok=True)
report = {}
contract = here / "grow.l0"
k = o.keel.resolve()
unit = k / "src/protocols/http/completion_http_server.c"
expected = "525d36d8869249be2f0f182dd8bc320d9b2b1cfd683ca32425151047320d49af"


def check(label, ok, **facts):
    report[label] = dict(passed=bool(ok), **facts)
    (out / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("ok" if ok else "FAIL", label, flush=True)
    if not ok:
        raise ValueError((label, facts))


def routes(source, name, inc, graph=None, spec=contract):
    opts = argparse.Namespace(source=source, function=name, contracts=spec, graph=graph,
                              I=list(map(str, inc)), system=[str(o.system)], clang=o.clang, audit=o.audit, lean=o.lean)
    flags = [x for i in inc for x in ("-I", i)]
    if graph is not None:
        flags.extend(["--graph", graph])
    proc = subprocess.run([o.crust, "verify-l0", "--function", name, "--contracts", spec,
                           *flags, "--system", o.system, source], capture_output=True, text=True, timeout=3600)
    n = json.loads(proc.stdout)
    if proc.returncode not in (0, 2) or n.get("failure") in ("infrastructure", "internal"):
        raise RuntimeError(n)
    try:
        p = verify(opts)
    except ValueError as exc:
        p = dict(status="unsupported", reason=str(exc))
    return n, p


def positive(label, *args):
    n, p = routes(*args)
    for route, receipt in (("native", n), ("reference", p)):
        (out / f"{label}.{route}.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    fields = ("source_sha256", "contracts_sha256", "graph_sha256", "graph", "dependencies", "function",
              "production_analysis_tokens_sha256", "requires", "ensures", "evidence_class")
    check(label, n["status"] == "l0_native_verified" and p["status"] == "l0_reference_verified"
          and all(n[key] == p[key] for key in fields) and p["model"]["key"] == audit_result["model"],
          native=n["status"], reference=p["status"], graph=n.get("graph_sha256"),
          dependencies=len(p.get("dependencies", {})))
    return p["graph"]


def negative(label, *args):
    n, p = routes(*args)
    independent = not label.startswith("source ") or n.get("reason") == "independent L0 correspondence refused"
    check(label, independent and n["status"] == p["status"] == "unsupported",
          native=n.get("reason", "")[:180], reference=p.get("reason", "")[:180])


def mutate(s, before, after):
    if s.count(before) != 1:
        raise ValueError(before)
    return s.replace(before, after)


check("registered TU", hashlib.sha256(unit.read_bytes()).hexdigest() == expected)
audit_result = audit(o.lean, out)
check("integrated audit", audit_result["historical"] == 123, **audit_result)
configured = subprocess.run(["make", "-C", str(k), "alloc-alignment"], capture_output=True, text=True,
                            timeout=600, check=True)
inc = [k / re.search(r"configured include directory[^:]*: (\S+)", configured.stdout).group(1)]
inc += [k / d for d in ("include", "src", "src/protocols/http", "src/protocols/http2", "vendor/llhttp")]
wire = positive("comp_tlsq_grow_cap", unit, "comp_tlsq_grow_cap", inc)
(out / "grow.ir").write_text(wire)

# Exercise both standalone cut decisions independently of either correspondence check.
edits = {
    "false invariant": ("ncap >= 0", "ncap < 0"),
    "failed establishment": ("ncap >= 0", "ncap >= 5"),
    "failed preservation": ("ncap >= 0", "ncap <= need"),
    "occupied scratch": ("fresh 5", "fresh 0"),
    "stale facts": ("forget 0 5", "forget 5"),
    "result identity": ("definition 0", "definition 1"),
    "stale local return": ("return local 2", "return local 3"),
    "missing concrete successor": ("then 1 else 2", "then 2 else 2"),
    "misplaced cut": ("cut 1 0", "cut 0 1"),
    "frame alias": ("frame 3 symbol 1", "frame 3 symbol 0"),
    "lost frame": ("preserve 1", "preserve 0"),
    "overflow": ("9223372036854775807", "9223372036854775809"),
    "early return": ("1 checked_mul 2 2 to 5 definition 0", "1 return local 2"),
    "invariant attachment": ("invariant 0", "invariant 1"),
    "wrong initializer": ("select 0 0", "select 1 0"),
    "wrong factor": ("checked_mul 2 2", "checked_mul 2 3"),
    "wrong comparison": ("ult 2 3", "ult 3 2"),
    "wrong carried value": ("carry 5", "carry 1"),
    "trailing operation": ("2 return local 2\n", "2 return local 2\n3 release 0\n")}
packets = {"valid": wire, **{key: mutate(wire, *edit) for key, edit in edits.items()}}
verdicts, _ = replay(o.lean, list(packets.values()))
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp).resolve()
    graph = work / "graph.ir"
    for (label, packet), lean in zip(packets.items(), verdicts, strict=True):
        graph.write_text(packet)
        run = subprocess.run([o.crust, "check-l0", graph], capture_output=True, text=True, timeout=60)
        native = run.stdout.strip()
        check("cut " + label, lean == (label == "valid") and native == ("accepted" if lean else "refused")
              and run.returncode == (0 if lean else 2), native=native, lean=lean)
    code = """#include <stddef.h>
static size_t grow(size_t cur, size_t need) {
    size_t ncap = cur ? cur : 16384;
    while (ncap < need) ncap *= 2;
    return ncap;
}
"""
    source = work / "grow.c"
    source.write_text(code)
    graph.write_text(wire)
    positive("synthetic", source, "grow", [], graph)
    for label, a, b, change in (
            ("entry identity", "cur ? cur", "need ? cur", "wrong initializer"),
            ("swapped branch", "ncap < need", "need < ncap", "wrong comparison"),
            ("coordinated source and graph", "ncap *= 2", "ncap *= 3", "wrong factor"),
            ("exit identity", "return ncap", "return need", "stale local return"),
            ("unapproved early exit", "ncap *= 2;", "{ if (ncap) return ncap; ncap *= 2; }", "early return"),
            ("side effect", "ncap < need", "ncap++ < need", "valid"),
            ("frame write", "ncap *= 2", "need *= 2", "lost frame"),
            ("skipped loop", "while", "if", "misplaced cut"),
            ("volatile", "size_t ncap", "volatile size_t ncap", "valid")):
        source.write_text(mutate(code, a, b))
        graph.write_text(packets[change])
        negative("source " + label, source, "grow", [], graph)
    source.write_text(code)
    graph.write_text(packets["missing concrete successor"])
    negative("correspondence missing edge", source, "grow", [], graph)
    changed = work / "bad.l0"
    changed.write_text(contract.read_text().replace("9223372036854775807", "18446744073709551615"))
    negative("weakened bound", source, "grow", [], None, changed)
check("unchanged TU", hashlib.sha256(unit.read_bytes()).hexdigest() == expected)
print(len(report), "checks passed")
