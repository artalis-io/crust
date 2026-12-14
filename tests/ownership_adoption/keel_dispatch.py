#!/usr/bin/env python3
"""Keel at `ee63966`: the dispatch in `on_body` (src/protocols/http/http1_parser_llhttp.c:157-167), unmodified,
verified by both routes under explicit premises (L3d, F7 progress for this one site).

    static int on_body(llhttp_t *p, const char *at, size_t len) {
        LlhttpParser *lp = p->data;
        KlHttpRequest *req = lp->current_req;
        if (req->body_reader) {
            if (req->body_reader->on_data(req->body_reader, at, len) < 0)
                return -1;
        }
        return 0;
    }

What is established, and what is premised:

* the receiver is reached by a stable read-only access path from formal p: `p->data` (a `void *`, explicitly
  designated by the contract as an LlhttpParser object), `->current_req`, `->body_reader` (nullable). Each
  dereference is a separate premise row (P0-P4); that every read of the path reads the same storage with no
  intervening write is checked in the source by both correspondence checkers (I1);
* the root is nullable: the null alternative premises and establishes nothing; the actual null test selects
  it; no dispatch is admitted on it (checked by the kernel and Lean, both alternatives);
* the receiver, when non-null, is the buffered reader (KlHttpBufReader, E1-E10) with the interface the factory
  kl_http_body_reader_buffer exported (E11, E12: imported); permission (E3), non-interference (N1) and temporal
  authority (T1) are separate premise rows; nothing about arbitrary readers is claimed;
* the dispatch is applied through the summary of buf_on_data, verified in its own unit
  (src/protocols/http/http_body_reader_buffer.c, an internal-linkage definition), pinned by the caller's
  contract to its unit and graph digests and bound across the units (configuration, shared header, slot type,
  layout);
* normal returns only; no termination of the provider; no claim about llhttp, the connection layer's
  lifecycle or any other callback.

Controls on the production source: a provider pin for another function (buf_on_complete, a slot of another
type), a shared loan (no permission for an exclusive provider), an incorrect designation of `p->data`, and a
receipt substitution (the provider's graph without its interface premise) are refused.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

PIN = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"
CONFIGURED_SHA256 = "1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04"
CALLER, PROVIDER = "src/protocols/http/http1_parser_llhttp.c", "src/protocols/http/http_body_reader_buffer.c"
HERE = Path(__file__).resolve().parent
COMMITTED = HERE / "keel/dispatch" / PIN[:12] / "on_body.receipt.json"
SLOTS = {"on_data": 0, "on_complete": 1, "on_error": 2, "destroy": 3}
PATH = {"steps": [{"member": "data", "designates": "LlhttpParser"}, {"member": "current_req"},
                  {"member": "body_reader"}], "nullable": True}
ZERO = "0" * 64

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "driver", "crust", "lean", "system", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--write", action="store_true", help="write the receipt as the committed one")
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
INCLUDES = [configured, root / "include", root / "src", root / "vendor/llhttp"]


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", str(opts.system)]


base = json.loads((HERE / "keel/buf_on_data.json").read_text())
provider_row = json.loads(json.dumps(next(r for r in base if r["function"] == "buf_on_data")))
provider_row["entry"]["interface"] = {"slots": SLOTS}


def contracts(label, pins, path=PATH, mode="exclusive", provider=provider_row):
    caller = json.loads(json.dumps(provider_row))
    caller["function"] = "on_body"
    caller["permissions"] = [{"parameter": 0, "permission": mode}]
    caller["entry"]["interface"] = {"slots": SLOTS, "providers": pins, "factory": "kl_http_body_reader_buffer"}
    caller["entry"]["path"] = path
    rows = [r for r in base if r["function"] != "buf_on_data"] + [provider, caller]
    target = opts.results / ("contracts-" + hashlib.sha256(label.encode()).hexdigest()[:12] + ".json")
    target.write_text(json.dumps(rows, indent=1))
    return target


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


# The provider's qualified evidence: its own native receipt in its own unit (placeholder pins only scope the
# caller's row out of that unit; the provider's graph does not depend on them).
own = native("buf_on_data", root / PROVIDER,
             contracts("provider", [dict(id=0, function="buf_on_data", linkage="internal", source_sha256=ZERO,
                                         graph_sha256=ZERO, contract_sha256=ZERO)]))
check("buf_on_data, with its premised interface, is verified in its own unit", own.get("status") == "native_verified",
      own.get("reason"))
pin = dict(id=0, function="buf_on_data", linkage="internal", source_sha256=own.get("source_sha256") or ZERO,
           graph_sha256=own.get("graph_sha256") or ZERO, contract_sha256=own.get("effective_contracts_sha256") or ZERO)
supplied = ["0=%s" % (root / PROVIDER)]
path = contracts("on_body", [pin])
n, r = native("on_body", root / CALLER, path, supplied), reference("on_body", root / CALLER, path, supplied)
check("on_body, native route: native_verified", n.get("status") == "native_verified", n.get("reason"))
check("on_body, qualified route: verified_with_trust, Lean accepted",
      r.get("status") == "verified_with_trust" and (r.get("witness") or {}).get("verdict") == "accepted",
      r.get("reason"))
check("both routes: the same caller graph, the same kernel graph with the embedded provider",
      n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
      n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and bool(n.get("kernel_graph_sha256")),
      [n.get("kernel_graph_sha256"), r.get("kernel_graph_sha256")])
strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
check("both routes: the same cross-unit binding of buf_on_data (all nine checks, its contract pinned)",
      strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
      len((n.get("dispatch_providers") or [{}])[0].get("binding", [])) == 9)
check("both routes: the same effective contract scope (caller and provider)",
      n.get("effective_contracts_sha256") == r.get("effective_contracts_sha256") and
      all(x.get("effective_contracts_sha256") == pin["contract_sha256"]
          for x in (n.get("dispatch_providers") or []) + (r.get("dispatch_providers") or [])))
check("both routes: the same premises", sorted(n.get("trusted_premises", [])) == sorted(r.get("requires", [])),
      sorted(set(n.get("trusted_premises", [])) ^ set(r.get("requires", [])))[:3])
for key in ("P0 path root", "P1 path step", "P2 path step", "P3 path step", "P4 receiver", "I1 receiver identity",
            "N1 non-interference", "T1 temporal authority", "E3 loan", "E11 interface", "E12 interface provenance"):
    check("premise row present: " + key, any("crust.entry." + key in t for t in n.get("trusted_premises", [])))

CONTROLS = [
    ("a pin for another function (buf_on_complete: another slot type)",
     dict(pins=[dict(pin, function="buf_on_complete")]), "unsupported"),
    ("a shared loan: no permission for the exclusive provider", dict(pins=[pin], mode="shared"), "rejected"),
    ("an incorrect designation of p->data (KlHttpRequest)",
     dict(pins=[pin], path=dict(PATH, steps=[{"member": "data", "designates": "KlHttpRequest"}, *PATH["steps"][1:]])),
     "unsupported"),
]
CONTROLS.append(("a contract substitution: another effective contract pinned for the same unit and graph",
                 dict(pins=[dict(pin, contract_sha256=hashlib.sha256(b"another contract").hexdigest())]),
                 "unsupported"))
CONTROLS.append(("a receipt substitution: the provider's graph pinned without its interface premise",
                 dict(pins=[dict(pin, graph_sha256=hashlib.sha256(b"substituted").hexdigest())]), "unsupported"))
controls = []
for label, kw, expected in CONTROLS:
    p = contracts(label, kw["pins"], kw.get("path", PATH), kw.get("mode", "exclusive"))
    cn = native("on_body", root / CALLER, p, supplied)
    cr = reference("on_body", root / CALLER, p, supplied)
    ok = cn.get("status") == expected and cr.get("status") == expected and \
        (cn.get("reason") or "").strip() == (cr.get("reason") or "").strip() or \
        (cn.get("status") == expected and cr.get("status") == expected and
         (cn.get("reason") or "").startswith("Clang rejected"))
    check("control, " + label + ": " + expected, ok, [cn.get("reason", "")[:160], cr.get("reason", "")[:160]])
    controls.append({"control": label, "expected": expected, "native": cn.get("status"), "reference": cr.get("status"),
                     "reason": cn.get("reason")})

receipt = {
    "site": "Keel %s %s:157-167 on_body, unmodified" % (PIN[:12], CALLER),
    "scope": "this dispatch site only: conditional on the premised buffered-reader interface or NULL; no claim for "
             "arbitrary readers, other callbacks, llhttp, or the connection layer's lifecycle; normal returns only",
    "evidence_class": "production dispatch site under explicit premises (F7 progress for this site only)",
    "keel": {"revision": revision, "configured_header_sha256": config_sha},
    "provider": {k: own.get(k) for k in ("function", "status", "source_sha256", "graph_sha256", "contracts_sha256")},
    "native": {k: n.get(k) for k in ("status", "graph_sha256", "kernel_graph_sha256", "source_sha256",
                                     "contracts_sha256", "trusted_premises", "ensures", "dispatch_providers")},
    "reference": {"status": r.get("status"), "kernel_graph_sha256": r.get("kernel_graph_sha256"),
                  "lean": (r.get("witness") or {}).get("verdict")},
    "controls": controls,
    "checks": checks,
}
(opts.results / "on_body.receipt.json").write_text(json.dumps(receipt, indent=1, sort_keys=True))
if opts.write:
    COMMITTED.parent.mkdir(parents=True, exist_ok=True)
    COMMITTED.write_text(json.dumps(receipt, indent=1, sort_keys=True) + "\n")
failed = [c for c in checks if not c["ok"]]
print("%d/%d production dispatch checks" % (len(checks) - len(failed), len(checks)))
sys.exit(1 if failed else 0)
