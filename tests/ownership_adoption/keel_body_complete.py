#!/usr/bin/env python3
"""Keel at `ee63966`: the dispatch in `conn_body_complete` (src/protocols/http/http_connection.c:597-611),
unmodified, verified by both routes under explicit premises (S2: E1, E2, unmodelled conditions, one imported
read-only call).

    static int conn_body_complete(KlHttpConn *c) {
        KlHttpBodyReader *br = c->req.body_reader;
        if (!br) return 1;
        if (c->stream.read_paused || c->state == KL_HTTP_CONN_SUSPENDED ||
            c->state == KL_HTTP_CONN_SENDING || c->state == KL_HTTP_CONN_CLOSED ||
            c->state == KL_HTTP_CONN_DRAINING || kl_http_conn_resumed_this_iteration(c)) {
            c->body_complete_owed = 1;
            return 0;
        }
        br->on_complete(br);
        return 1;
    }

What is established, and what is premised:

* the receiver is reached by the stable access path `c->req.body_reader` (P0-P2, I1), held in the path local `br`;
  the actual null test selects the nullable root's alternative;
* the condition is unmodelled: it reads `c->stream.read_paused` and `c->state` (declared reads: unconstrained
  values, used only in the condition) and calls `kl_http_conn_resumed_this_iteration(c)` under a narrowly scoped
  imported read-only contract (C0): the call preserves every tracked object, lifetime, permission and loan, the
  path's storage and the interface bindings, and returns an unconstrained int. C0 is a trusted premise: its
  implementation (http_server_core.c) is not verified. The condition is one nondeterministic choice: both
  successors are verified;
* `c->body_complete_owed = 1` is a declared member write (E2), checked disjoint from `req.body_reader` in the
  configured layout, its writability and separation premised (W0);
* the dispatch through slot on_complete applies the E1 summary of buf_on_complete, verified in its own unit and
  pinned; the int results are the literals the source returns;
* normal returns only; no claim about the carry pass that delivers an owed on_complete, the connection's
  lifecycle or route handlers.

Controls on the production source (contract variations only): an undeclared read, the import undeclared, an
import with another signature, a read declared as a write, a pin for another function, a contract substitution
and a receipt substitution.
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
CALLER, PROVIDER = "src/protocols/http/http_connection.c", "src/protocols/http/http_body_reader_buffer.c"
HERE = Path(__file__).resolve().parent
COMMITTED = HERE / "keel/dispatch" / PIN[:12] / "conn_body_complete.receipt.json"
SLOTS = {"on_data": 0, "on_complete": 1, "on_error": 2, "destroy": 3}
PATH = {"steps": [{"member": "body_reader", "within": ["req"]}], "nullable": True}
ACCESSES = [{"level": 0, "member": "read_paused", "within": ["stream"], "access": "read"},
            {"level": 0, "member": "state", "access": "read"},
            {"level": 0, "member": "body_complete_owed", "access": "write"}]
IMPORTS = [{"function": "kl_http_conn_resumed_this_iteration", "argument": 0}]
VALUES = None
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
INCLUDES = [configured, root / "include", root / "src", root / "src/protocols/http", root / "src/protocols/http2",
            root / "vendor/llhttp"]


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", str(opts.system)]


base = json.loads((HERE / "keel/buf_on_complete.json").read_text())
provider_row = json.loads(json.dumps(next(r for r in base if r["function"] == "buf_on_complete")))
provider_row["entry"]["interface"] = {"slots": SLOTS}


def contracts(label, pins, path=PATH, accesses=ACCESSES, values=VALUES, provider=provider_row, caller_rows=True,
              imports=IMPORTS):
    caller = json.loads(json.dumps(provider_row))
    caller["function"] = "conn_body_complete"
    caller["result"] = {"scalar": True}
    if imports is not None:
        caller["entry"]["imports"] = imports
    caller["entry"]["interface"] = {"slots": SLOTS, "providers": pins, "factory": "kl_http_body_reader_buffer"}
    caller["entry"]["path"] = path
    if accesses is not None:
        caller["entry"]["accesses"] = accesses
    if values is not None:
        caller["entry"]["values"] = values
    rows = [r for r in base if r["function"] != "buf_on_complete"] + [provider] + ([caller] if caller_rows else [])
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
# buf_on_complete has no scalars or size inputs (as buf_on_error: verified as a dispatch target since the B1 fix).
own = native("buf_on_complete", root / PROVIDER, contracts("provider", [], caller_rows=False))
check("buf_on_complete, with its premised interface, is verified in its own unit",
      own.get("status") == "native_verified", own.get("reason"))
own_r = reference("buf_on_complete", root / PROVIDER, contracts("provider", [], caller_rows=False))
check("buf_on_complete, qualified route: verified_with_trust, Lean accepted",
      own_r.get("status") == "verified_with_trust" and (own_r.get("witness") or {}).get("verdict") == "accepted",
      own_r.get("reason"))
pin = dict(id=1, function="buf_on_complete", linkage="internal", source_sha256=own.get("source_sha256") or ZERO,
           graph_sha256=own.get("graph_sha256") or ZERO, contract_sha256=own.get("effective_contracts_sha256") or ZERO)
supplied = ["1=%s" % (root / PROVIDER)]
path = contracts("conn_body_complete", [pin])
n = native("conn_body_complete", root / CALLER, path, supplied)
r = reference("conn_body_complete", root / CALLER, path, supplied)
check("conn_body_complete, native route: native_verified", n.get("status") == "native_verified", n.get("reason"))
check("conn_body_complete, qualified route: verified_with_trust, Lean accepted",
      r.get("status") == "verified_with_trust" and (r.get("witness") or {}).get("verdict") == "accepted",
      r.get("reason"))
check("both routes: the same caller graph, the same kernel graph with the embedded provider",
      n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
      n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and bool(n.get("kernel_graph_sha256")),
      [n.get("kernel_graph_sha256"), r.get("kernel_graph_sha256")])
strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
check("both routes: the same cross-unit binding of buf_on_complete (all nine checks, its contract pinned)",
      strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
      len((n.get("dispatch_providers") or [{}])[0].get("binding", [])) == 9)
check("both routes: the same effective contract scope (caller and provider)",
      n.get("effective_contracts_sha256") == r.get("effective_contracts_sha256") and
      all(x.get("effective_contracts_sha256") == pin["contract_sha256"]
          for x in (n.get("dispatch_providers") or []) + (r.get("dispatch_providers") or [])))
check("both routes: the same premises", sorted(n.get("trusted_premises", [])) == sorted(r.get("requires", [])),
      sorted(set(n.get("trusted_premises", [])) ^ set(r.get("requires", [])))[:3])
for key in ("P0 path root", "P1 path step: the object the previous step designates has member req.body_reader",
            "P2 receiver", "W0 member write: the object formal c designates is writable at member body_complete_owed",
            "C0 imported call: kl_http_conn_resumed_this_iteration, called with the object formal c designates, is a "
            "trusted imported contract, not verified",
            "I1 receiver identity", "N1 non-interference", "T1 temporal authority", "E3 loan", "E11 interface",
            "E12 interface provenance"):
    check("premise row present: " + key, any("crust.entry." + key in t for t in n.get("trusted_premises", [])))
footprints = lambda x: ((x.get("source_correspondence") or {}).get("borrowed_record") or {}).get("member_writes")
check("both routes: the same checked member-write footprints, each disjoint from req.body_reader",
      footprints(n) == footprints(r) and bool(footprints(n)) and all(
          w["offset"] + w["size"] <= w["path_offset"] or w["path_offset"] + w["path_size"] <= w["offset"]
          for w in footprints(n)), [footprints(n), footprints(r)])
check("both routes: the declared member writes are stated in the ensures",
      any(e.startswith("declared member writes:") for e in n.get("ensures", [])) and
      any(e.startswith("declared member writes:") for e in r.get("ensures", [])))
check("both routes: the unmodelled condition is stated in the ensures, both successors verified",
      any(e.startswith("unmodelled conditions:") for e in n.get("ensures", [])) and
      n.get("ensures") == r.get("ensures"))
graph = (n.get("lowering") or {}).get("ir", "")
check("the condition is one nondeterministic choice in the graph (a two-target edges), the owed and the dispatch "
      "alternatives both present", any(len(l.split()) == 3 and l.split()[0] == "edges" for l in graph.splitlines())
      and "dispatch " in graph and "return_int 0" in graph and "return_int 1" in graph)
check("both routes: the same number of feasible source paths",
      (n.get("source_correspondence") or {}).get("feasible_source_paths") ==
      (r.get("source_correspondence") or {}).get("feasible_source_paths"),
      [(n.get("source_correspondence") or {}).get("feasible_source_paths"),
       (r.get("source_correspondence") or {}).get("feasible_source_paths")])

CONTROLS = [
    ("an undeclared read (state omitted from the accesses)",
     dict(pins=[pin], accesses=[ACCESSES[0], ACCESSES[2]]), "unsupported"),
    ("the imported call undeclared", dict(pins=[pin], imports=None), "unsupported"),
    ("an import of a function with another signature (kl_http_conn_body_cut: void)",
     dict(pins=[pin], imports=[{"function": "kl_http_conn_body_cut", "argument": 0}]), "unsupported"),
    ("a read declared as a write (state: an enum member)",
     dict(pins=[pin], accesses=[ACCESSES[0], dict(ACCESSES[1], access="write"), ACCESSES[2]]), "unsupported"),
    ("the write undeclared (body_complete_owed)", dict(pins=[pin], accesses=ACCESSES[:2]), "unsupported"),
    ("a pin for another function (buf_on_error: the same slot type, another slot)",
     dict(pins=[dict(pin, function="buf_on_error")]), "unsupported"),
]
CONTROLS.append(("a contract substitution: another effective contract pinned for the same unit and graph",
                 dict(pins=[dict(pin, contract_sha256=hashlib.sha256(b"another contract").hexdigest())]),
                 "unsupported"))
CONTROLS.append(("a receipt substitution: the provider's graph pinned without its interface premise",
                 dict(pins=[dict(pin, graph_sha256=hashlib.sha256(b"substituted").hexdigest())]), "unsupported"))
controls = []
for label, kw, expected in CONTROLS:
    p = contracts(label, kw["pins"], kw.get("path", PATH), kw.get("accesses", ACCESSES), kw.get("values", VALUES),
                  imports=kw.get("imports", IMPORTS))
    cn = native("conn_body_complete", root / CALLER, p, supplied)
    cr = reference("conn_body_complete", root / CALLER, p, supplied)
    ok = cn.get("status") == expected and cr.get("status") == expected and \
        (cn.get("reason") or "").strip() == (cr.get("reason") or "").strip() or \
        (cn.get("status") == expected and cr.get("status") == expected and
         (cn.get("reason") or "").startswith("Clang rejected"))
    check("control, " + label + ": " + expected, ok, [cn.get("reason", "")[:160], cr.get("reason", "")[:160]])
    controls.append({"control": label, "expected": expected, "native": cn.get("status"), "reference": cr.get("status"),
                     "reason": cn.get("reason")})

receipt = {
    "site": "Keel %s %s:597-611 conn_body_complete, unmodified" % (PIN[:12], CALLER),
    "scope": "this dispatch site only: conditional on the premised buffered-reader interface or NULL, on the "
             "premised writability and separation of body_complete_owed, and on the imported read-only contract of "
             "kl_http_conn_resumed_this_iteration (C0, trusted, its implementation not verified); no claim for the "
             "carry pass that delivers an owed on_complete, arbitrary readers, route handlers, or the connection "
             "layer's lifecycle; normal returns only",
    "evidence_class": "production dispatch site under explicit premises (S2; F7 not promoted)",
    "imported_contracts": [{"function": "kl_http_conn_resumed_this_iteration", "argument": "formal c (path level 0)",
                            "contract": "read-only: preserves tracked objects, lifetimes, permissions and loans, the "
                                        "access path's storage and the interface bindings; int result unconstrained, "
                                        "used only in a condition",
                            "status": "trusted premise C0; its implementation (src/protocols/http/http_server_core.c"
                                      ":685-688) is not verified"}],
    "capabilities": {"reused": ["L3a-L3d dispatch", "closed chain", "L1 provider receipt (buf_on_complete)",
                                "E1 entry-conditioned summaries", "E2 embedded path step and declared writes",
                                "the B1 fix"],
                     "new": ["declared member reads (unconstrained, conditions only)", "imported read-only call "
                             "contract (C0)", "unmodelled conditions as the model's existing nondeterministic edges"]},
    "keel": {"revision": revision, "configured_header_sha256": config_sha},
    "provider": {**{k: own.get(k) for k in ("function", "status", "source_sha256", "graph_sha256", "contracts_sha256")},
                 "reference": own_r.get("status"), "lean": (own_r.get("witness") or {}).get("verdict")},
    "graph": graph,
    "member_writes": footprints(n),
    "native": {k: n.get(k) for k in ("status", "graph_sha256", "kernel_graph_sha256", "source_sha256",
                                     "contracts_sha256", "trusted_premises", "ensures", "dispatch_providers")},
    "reference": {"status": r.get("status"), "kernel_graph_sha256": r.get("kernel_graph_sha256"),
                  "lean": (r.get("witness") or {}).get("verdict")},
    "controls": controls,
    "checks": checks,
}
(opts.results / "conn_body_complete.receipt.json").write_text(json.dumps(receipt, indent=1, sort_keys=True))
if opts.write:
    COMMITTED.parent.mkdir(parents=True, exist_ok=True)
    COMMITTED.write_text(json.dumps(receipt, indent=1, sort_keys=True) + "\n")
failed = [c for c in checks if not c["ok"]]
print("%d/%d production dispatch checks" % (len(checks) - len(failed), len(checks)))
sys.exit(1 if failed else 0)
