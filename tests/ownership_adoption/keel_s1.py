#!/usr/bin/env python3
"""S1: Keel ee63966's `kl_http_request_body_complete` (src/protocols/http/http_connection.c:613-620), unmodified,
verified as two independently admitted entry alternatives through both routes (increment D, their combination, is
deferred):

- A (`req->_server_ctx == NULL`, premise Q1): the access path `req->body_reader` (nullable), the request's own
  reader's `on_complete` dispatched to the qualified buf_on_complete (S1-C: the decided test's selected branch);
- B (`req->_server_ctx != NULL`, the path's first step, premised by P1): the path `req->_server_ctx` (through the
  bound accessor `kl_http_request_conn`, designating KlHttpConn) then `req.body_reader` (nullable), applying S2
  (`conn_body_complete`) by `call_nullable` (M1.2): S2 is a qualified nullable-entry provider, pinned to its
  existing qualified receipt (the committed S2 receipt's unit, graph and kernel graph digests), not flattened.

Checked: the pinned Keel; S2 reverified with the committed receipt's identity; S2's nullable summary by the native
kernel and the Lean reference (equal); both alternatives by both routes (graph, kernel graph, binding, premises
agreeing); B's call_nullable, binding and receiver-dependent premise dispositions, S2's W and C premises
propagated; controls (B without `nullable`, B pinned to a substituted S2 graph, B pinned to another function, A with
the condition reversed, B with the condition reversed). Production evidence for each alternative under its own
premises; S1 as a whole is not claimed.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PIN = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"
CONFIGURED_SHA256 = "1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04"
CALLER, PROVIDER = "src/protocols/http/http_connection.c", "src/protocols/http/http_body_reader_buffer.c"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
S2_RECEIPT = HERE / "keel/dispatch" / PIN[:12] / "conn_body_complete.receipt.json"
SLOTS = {"on_data": 0, "on_complete": 1, "on_error": 2, "destroy": 3}
ACCESSES = [{"level": 0, "member": "read_paused", "within": ["stream"], "access": "read"},
            {"level": 0, "member": "state", "access": "read"},
            {"level": 0, "member": "body_complete_owed", "access": "write"}]
IMPORTS = [{"function": "kl_http_conn_resumed_this_iteration", "argument": 0}]
COND = {"member": "_server_ctx", "designates": "KlHttpConn", "accessor": "kl_http_request_conn"}
S1 = "kl_http_request_body_complete"

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "driver", "crust", "lean", "system", "results", "kernel"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
opts.results.mkdir(parents=True, exist_ok=True)
checks = []


def check(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:300] if detail is not None else ''}")
    checks.append({"check": label, "ok": bool(ok), "detail": detail})
    return ok


root = opts.root.resolve()
revision = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"], capture_output=True,
                       text=True).stdout.strip()
if not check("Keel is the pinned revision, with unmodified tracked sources", revision == PIN and not dirty,
             {"revision": revision, "modified": dirty[:200]}):
    sys.exit(1)
make = subprocess.run(["make", "-C", str(root), "alloc-alignment"], capture_output=True, text=True, timeout=600)
directory = re.search(r"configured include directory[^:]*: (\S+)", make.stdout)
configured = root / directory.group(1) if directory else None
header = configured / "keel/alloc_config.h" if configured else None
config_sha = hashlib.sha256(header.read_bytes()).hexdigest() if header and header.exists() else None
if not check("Keel configures its allocation alignment, with the pinned configured header",
             config_sha == CONFIGURED_SHA256, config_sha):
    sys.exit(1)
INCLUDES = [configured, root / "include", root / "src", root / "src/protocols/http", root / "src/protocols/http2",
            root / "vendor/llhttp"]


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", str(opts.system)]


def write(rows, tag):
    p = opts.results / ("%s-%s.json" % (tag, hashlib.sha256(json.dumps(rows).encode()).hexdigest()[:12]))
    p.write_text(json.dumps(rows, indent=1))
    return p


def native(function, source, path, providers=()):
    run = subprocess.run([str(opts.crust), "verify", "--function", function, "--contracts", str(path), *config(),
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def reference(function, source, path, providers=()):
    run = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", function, "--contracts",
                          str(path), "--lean", str(opts.lean), *config(),
                          *sum((["--provider", p] for p in providers), [])],
                         capture_output=True, text=True, timeout=7200)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def strip(ps):
    return [{k: v for k, v in p.items() if k != "status"} for p in ps or []]


def agree(n, r):
    return (n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
            n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and bool(n.get("kernel_graph_sha256")) and
            strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
            n.get("trusted_premises") == r.get("requires"))


def pin_of(i, function, receipt):
    return dict(id=i, function=function, linkage="internal", source_sha256=receipt.get("source_sha256"),
                graph_sha256=receipt.get("graph_sha256"), contract_sha256=receipt.get("effective_contracts_sha256"))


# ---- the dispatch provider and S2, each verified in its own unit (S2's contract as its committed harness's)
base = json.loads((HERE / "keel/buf_on_complete.json").read_text())
prov = json.loads(json.dumps(next(r for r in base if r["function"] == "buf_on_complete")))
prov["entry"]["interface"] = {"slots": SLOTS}
rest = [r for r in base if r["function"] != "buf_on_complete"]
own = native("buf_on_complete", root / PROVIDER, write(rest + [prov], "provider"))
check("buf_on_complete is verified in its own unit", own.get("status") == "native_verified", own.get("reason"))
P1 = pin_of(1, "buf_on_complete", own)
s2 = json.loads(json.dumps(prov))
s2["function"] = "conn_body_complete"
s2["result"] = {"scalar": True}
s2["entry"].update(imports=IMPORTS, interface={"slots": SLOTS, "providers": [P1], "factory": "kl_http_body_reader_buffer"},
                   path={"steps": [{"member": "body_reader", "within": ["req"]}], "nullable": True}, accesses=ACCESSES)
S2_PROVIDERS = ["1=%s" % (root / PROVIDER)]
s2_own = native("conn_body_complete", root / CALLER, write(rest + [prov, s2], "s2"), S2_PROVIDERS)
committed = json.loads(S2_RECEIPT.read_text())["native"]
check("S2 (conn_body_complete) is verified in its own unit, with the committed S2 receipt's identity (unit, graph "
      "and kernel graph digests): its existing qualified contract",
      s2_own.get("status") == "native_verified" and
      all(s2_own.get(k) == committed.get(k) for k in ("source_sha256", "graph_sha256", "kernel_graph_sha256")),
      {k: (s2_own.get(k), committed.get(k)) for k in ("source_sha256", "graph_sha256", "kernel_graph_sha256")})
P2 = pin_of(2, "conn_body_complete", s2_own)
P2.pop("id")

# ---- S2 as a nullable direct provider: its nullable summary, by the native kernel and the Lean reference
sys.path.insert(0, str(ROOT / "src/contracts"))
import lean_reference  # noqa: E402
from lean_model import model_directory  # noqa: E402
REF = str(lean_reference.resolve(opts.lean, model_directory(opts.lean)).executable)
with tempfile.NamedTemporaryFile("w", suffix=".ir", delete=False, dir=opts.results) as f:
    f.write(s2_own.get("kernel_ir") or "")
k_sum = subprocess.run([str(opts.kernel), "--nullable-summary", f.name], capture_output=True, text=True).stdout
l_sum = subprocess.run([REF, "nullable-summary", f.name], capture_output=True, text=True).stdout
check("S2's nullable summary: accepted, the native kernel's equal to Lean's, null value 1 (no reader: nothing to "
      "do), live classes from both child states", '"accepted"' in k_sum and
      sorted(k_sum.splitlines()) == sorted(l_sum.splitlines()) and '"null_value":"1"' in k_sum and
      '"entry":"null"' in k_sum and '"entry":"live"' in k_sum, {"kernel": k_sum, "lean": l_sum})


def alternative(which, condition=None, nullable_pin=True, call_pin=None):
    r = json.loads(json.dumps(prov))
    r["function"], r["linkage"], r["result"] = S1, "external", {"void": True}
    if which == "A":
        r["entry"].update(interface={"slots": SLOTS, "providers": [P1], "factory": "kl_http_body_reader_buffer"},
                          path={"steps": [{"member": "body_reader"}], "nullable": True},
                          condition=condition or dict(COND, null=True))
        return rest + [prov, r], S2_PROVIDERS
    call = dict(call_pin or P2, id=2, argument=1, **({"nullable": True} if nullable_pin else {}))
    r["entry"].update(interface={"slots": SLOTS, "factory": "kl_http_body_reader_buffer"},
                      path={"steps": [dict(COND), {"member": "body_reader", "within": ["req"]}], "nullable": True},
                      accesses=[dict(a, level=1) for a in ACCESSES], calls=[call],
                      condition=condition or dict(COND, null=False))
    return rest + [prov, s2, r], ["2=%s" % (root / CALLER), *S2_PROVIDERS]


results = {}
for which in ("A", "B"):
    rows, provs = alternative(which)
    p = write(rows, "s1" + which)
    n, r = native(S1, root / CALLER, p, provs), reference(S1, root / CALLER, p, provs)
    results[which] = (n, r)
    check("S1 alternative %s: native_verified and verified_with_trust (Lean accepted)" % which,
          n.get("status") == "native_verified" and r.get("status") == "verified_with_trust" and
          (r.get("witness") or {}).get("verdict") == "accepted",
          [(n.get("reason") or "")[:200], (r.get("reason") or "")[:200]])
    check("S1 alternative %s: both routes agree on graph, kernel graph, binding and premises" % which, agree(n, r))
na, nb = results["A"][0], results["B"][0]
check("A: its condition is its own premise Q1 (null at entry); B adds none (P1 premises the non-null value)",
      any("crust.entry.Q1 " in t for t in na.get("trusted_premises") or []) and
      not any("crust.entry.Q1" in t for t in nb.get("trusted_premises") or []))
ir_b = (nb.get("lowering") or {}).get("ir", "")
check("B: the S2 call is `call_nullable` at path level 1 (S2 applied by its summary, not flattened)",
      any(l.split()[:1] == ["call_nullable"] for l in ir_b.splitlines()) and
      not any(l.split()[:1] == ["call"] for l in ir_b.splitlines()) and "provider 2 direct" in (nb.get("kernel_ir") or ""))
dp = (nb.get("dispatch_providers") or [{}])[0]
check("B: S2's binding: the pinned function, unit, graph and contract, its nullable-entry declaration the callee's",
      "the call's nullable-entry declaration is the callee's" in dp.get("binding", []) and
      any("its verified graph is the pinned qualified one (sha256 %s)" % committed["graph_sha256"] in c
          for c in dp.get("binding", [])), dp.get("binding"))
record = dp.get("premises", [])
check("B: S2's record premises (E rows) discharged for the live receiver only; its W and C premises propagated "
      "(instantiated at level 1)",
      all("live receiver only" in x["reason"] for x in record if "=crust.entry.E" in x["premise"]) and
      any(x["disposition"] == "propagated" and "W0 " in x["premise"] for x in record) and
      any(x["disposition"] == "propagated" and "C0 " in x["premise"] for x in record))
check("B: the propagated premises are in S1's premises, with provenance (W1 body_complete_owed, C1 import)",
      any("instantiated key W1" in t for t in nb.get("trusted_premises") or []) and
      any("instantiated key C1" in t for t in nb.get("trusted_premises") or []))

CONTROLS = [
    ("B with the S2 call pinned without `nullable`", "B", dict(nullable_pin=False)),
    ("B pinned to a substituted S2 graph", "B",
     dict(call_pin=dict(P2, graph_sha256=hashlib.sha256(b"substituted").hexdigest()))),
    ("B pinned to another function (buf_on_complete)", "B", dict(call_pin=dict(P1, function="buf_on_complete"))),
    ("A with its condition reversed (non-null: not its path's first step)", "A",
     dict(condition=dict(COND, null=False))),
    ("B with its condition reversed (null: contradicts P1)", "B", dict(condition=dict(COND, null=True))),
]
controls = []
for label, which, kw in CONTROLS:
    rows, provs = alternative(which, **kw)
    p = write(rows, "control")
    cn, cr = native(S1, root / CALLER, p, provs), reference(S1, root / CALLER, p, provs)
    ok = cn.get("status") in ("unsupported", "rejected") and cr.get("status") in ("unsupported", "rejected")
    check("control, " + label + ": refused by both routes", ok,
          [(cn.get("reason") or "")[:160], (cr.get("reason") or "")[:160]])
    controls.append({"control": label, "native": cn.get("status"), "reference": cr.get("status"),
                     "reason": cn.get("reason")})

receipt = {
    "site": "Keel %s %s:613-620 %s, unmodified" % (PIN[:12], CALLER, S1),
    "scope": "two entry alternatives, each verified under its own premises; their combination (increment D) is not "
             "claimed. A: the request without a connection (Q1); B: with one (P1), applying S2's qualified contract "
             "by call_nullable. Normal returns only; no lifecycle, route-handler or destroy claim",
    "evidence_class": "production function, per alternative, under explicit premises (S1 not promoted)",
    "s2": {"committed_receipt": str(S2_RECEIPT.relative_to(ROOT)),
           **{k: s2_own.get(k) for k in ("source_sha256", "graph_sha256", "kernel_graph_sha256")},
           "nullable_summary": {"kernel": k_sum.splitlines(), "lean": l_sum.splitlines()}},
    "alternatives": {w: {"native": n.get("status"), "reference": r.get("status"),
                         "lean": (r.get("witness") or {}).get("verdict"),
                         "graph_sha256": n.get("graph_sha256"), "kernel_graph_sha256": n.get("kernel_graph_sha256"),
                         "premises": n.get("trusted_premises"),
                         "dispatch_providers": n.get("dispatch_providers")} for w, (n, r) in results.items()},
    "controls": controls,
    "keel": {"revision": revision, "configured_header_sha256": config_sha},
    "checks": checks,
}
(opts.results / "s1.receipt.json").write_text(json.dumps(receipt, indent=1))
failed = [c["check"] for c in checks if not c["ok"]]
print("%d/%d S1 production checks" % (len(checks) - len(failed), len(checks)))
sys.exit(1 if failed else 0)
