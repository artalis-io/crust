#!/usr/bin/env python3
"""Keel at `ee63966`: the dispatch in `conn_body_error` (src/protocols/http/http_connection.c:553-557), unmodified,
verified by both routes under explicit premises (S4: E1 entry-conditioned summaries, E2 member-disjoint writes).

    static void conn_body_error(KlHttpConn *c, int status) {
        c->body_cut = 1;
        c->body_error_status = status;
        if (c->req.body_reader) c->req.body_reader->on_error(c->req.body_reader);
    }

What is established, and what is premised:

* the receiver is reached by a stable access path from formal c: `c->req.body_reader` (an embedded member `req`,
  then the nullable pointer member `body_reader`), one premise row (P1); every read of the path reads the same
  storage with no intervening write to it, checked in the source by both correspondence checkers (I1);
* E2: the two writes `c->body_cut = 1` and `c->body_error_status = status` are declared member writes of the path
  object at level 0. Both checkers and the lowering compute each written member's configured byte range and refuse
  unless it is disjoint from the path member `req.body_reader` in the same object; the writes emit no operation, no
  value of a written member is claimed and no fact depends on one. Writability of those members and their separation
  from R, R's child and every other object the path reaches are premised per write (W0 rows), not established;
* E1: buf_on_error's summary distinguishes its entry states (the child retained from a live entry, null from a null
  entry); the caller applies only the classes whose entry state matches its own at the call, with the mechanically
  proved completeness of that filter (withEntry_complete, F-E1.1);
* the root is nullable: the null alternative premises and establishes nothing; the actual null test selects it;
* the receiver, when non-null, is the buffered reader (KlHttpBufReader, E1-E7) with the interface the factory
  kl_http_body_reader_buffer exported (E11, E12: imported); permission (E3), non-interference (N1) and temporal
  authority (T1) are separate premise rows;
* the dispatch is applied through the summary of buf_on_error, verified in its own unit, pinned by the caller's
  contract to its unit, graph and contract digests and bound across the units;
* normal returns only; nothing about what on_error does beyond its verified provider, the connection's lifecycle,
  route handlers or any other site is claimed.

Controls on the production source (contract variations only; the source is never modified): an undeclared write, a
missing value formal, a write declared on another path level, the path member itself declared as a write, an
undeclared embedded member, a pin for another function, a contract substitution and a receipt substitution.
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
COMMITTED = HERE / "keel/dispatch" / PIN[:12] / "conn_body_error.receipt.json"
SLOTS = {"on_data": 0, "on_complete": 1, "on_error": 2, "destroy": 3}
PATH = {"steps": [{"member": "body_reader", "within": ["req"]}], "nullable": True}
ACCESSES = [{"level": 0, "member": "body_cut", "access": "write"},
            {"level": 0, "member": "body_error_status", "access": "write"}]
VALUES = [1]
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


base = json.loads((HERE / "keel/buf_on_error.json").read_text())
provider_row = json.loads(json.dumps(next(r for r in base if r["function"] == "buf_on_error")))
provider_row["entry"]["interface"] = {"slots": SLOTS}


def contracts(label, pins, path=PATH, accesses=ACCESSES, values=VALUES, provider=provider_row, caller_rows=True):
    caller = json.loads(json.dumps(provider_row))
    caller["function"] = "conn_body_error"
    caller["entry"]["interface"] = {"slots": SLOTS, "providers": pins, "factory": "kl_http_body_reader_buffer"}
    caller["entry"]["path"] = path
    if accesses is not None:
        caller["entry"]["accesses"] = accesses
    if values is not None:
        caller["entry"]["values"] = values
    rows = [r for r in base if r["function"] != "buf_on_error"] + [provider] + ([caller] if caller_rows else [])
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
# buf_on_error has no scalars or size inputs: before the B1 fix (path facts for every premised interface) both
# checkers refused it as a source-qualified dispatch target.
own = native("buf_on_error", root / PROVIDER, contracts("provider", [], caller_rows=False))
check("buf_on_error, with its premised interface, is verified in its own unit", own.get("status") == "native_verified",
      own.get("reason"))
own_r = reference("buf_on_error", root / PROVIDER, contracts("provider", [], caller_rows=False))
check("buf_on_error, qualified route: verified_with_trust, Lean accepted",
      own_r.get("status") == "verified_with_trust" and (own_r.get("witness") or {}).get("verdict") == "accepted",
      own_r.get("reason"))
pin = dict(id=2, function="buf_on_error", linkage="internal", source_sha256=own.get("source_sha256") or ZERO,
           graph_sha256=own.get("graph_sha256") or ZERO, contract_sha256=own.get("effective_contracts_sha256") or ZERO)
supplied = ["2=%s" % (root / PROVIDER)]
path = contracts("conn_body_error", [pin])
n = native("conn_body_error", root / CALLER, path, supplied)
r = reference("conn_body_error", root / CALLER, path, supplied)
check("conn_body_error, native route: native_verified", n.get("status") == "native_verified", n.get("reason"))
check("conn_body_error, qualified route: verified_with_trust, Lean accepted",
      r.get("status") == "verified_with_trust" and (r.get("witness") or {}).get("verdict") == "accepted",
      r.get("reason"))
check("both routes: the same caller graph, the same kernel graph with the embedded provider",
      n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
      n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and bool(n.get("kernel_graph_sha256")),
      [n.get("kernel_graph_sha256"), r.get("kernel_graph_sha256")])
strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
check("both routes: the same cross-unit binding of buf_on_error (all nine checks, its contract pinned)",
      strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
      len((n.get("dispatch_providers") or [{}])[0].get("binding", [])) == 9)
check("both routes: the same effective contract scope (caller and provider)",
      n.get("effective_contracts_sha256") == r.get("effective_contracts_sha256") and
      all(x.get("effective_contracts_sha256") == pin["contract_sha256"]
          for x in (n.get("dispatch_providers") or []) + (r.get("dispatch_providers") or [])))
check("both routes: the same premises", sorted(n.get("trusted_premises", [])) == sorted(r.get("requires", [])),
      sorted(set(n.get("trusted_premises", [])) ^ set(r.get("requires", [])))[:3])
for key in ("P0 path root", "P1 path step: the object the previous step designates has member req.body_reader",
            "P2 receiver", "W0 member write: the object formal c designates is writable at member body_cut",
            "W0 member write: the object formal c designates is writable at member body_error_status",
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

CONTROLS = [
    ("an undeclared write (body_error_status omitted from the accesses)",
     dict(pins=[pin], accesses=ACCESSES[:1]), "unsupported"),
    ("a missing value formal (status not declared)", dict(pins=[pin], values=None), "unsupported"),
    ("a write declared on another path level (the receiver's object)",
     dict(pins=[pin], accesses=[ACCESSES[0], dict(ACCESSES[1], level=1)]), "unsupported"),
    ("the path member itself declared as a write (req.body_reader)",
     dict(pins=[pin], accesses=ACCESSES + [{"level": 0, "member": "body_reader", "within": ["req"], "access": "write"}]),
     "unsupported"),
    ("the embedded member undeclared (body_reader as a member of the connection)",
     dict(pins=[pin], path={"steps": [{"member": "body_reader"}], "nullable": True}), "unsupported"),
    ("a pin for another function (buf_on_complete: the same slot type, another slot)",
     dict(pins=[dict(pin, function="buf_on_complete")]), "unsupported"),
]
CONTROLS.append(("a contract substitution: another effective contract pinned for the same unit and graph",
                 dict(pins=[dict(pin, contract_sha256=hashlib.sha256(b"another contract").hexdigest())]),
                 "unsupported"))
CONTROLS.append(("a receipt substitution: the provider's graph pinned without its interface premise",
                 dict(pins=[dict(pin, graph_sha256=hashlib.sha256(b"substituted").hexdigest())]), "unsupported"))
controls = []
for label, kw, expected in CONTROLS:
    p = contracts(label, kw["pins"], kw.get("path", PATH), kw.get("accesses", ACCESSES), kw.get("values", VALUES))
    cn = native("conn_body_error", root / CALLER, p, supplied)
    cr = reference("conn_body_error", root / CALLER, p, supplied)
    ok = cn.get("status") == expected and cr.get("status") == expected and \
        (cn.get("reason") or "").strip() == (cr.get("reason") or "").strip() or \
        (cn.get("status") == expected and cr.get("status") == expected and
         (cn.get("reason") or "").startswith("Clang rejected"))
    check("control, " + label + ": " + expected, ok, [cn.get("reason", "")[:160], cr.get("reason", "")[:160]])
    controls.append({"control": label, "expected": expected, "native": cn.get("status"), "reference": cr.get("status"),
                     "reason": cn.get("reason")})

receipt = {
    "site": "Keel %s %s:553-557 conn_body_error, unmodified" % (PIN[:12], CALLER),
    "scope": "this dispatch site only: conditional on the premised buffered-reader interface or NULL and on the "
             "premised writability and separation of the two written connection members; no claim for arbitrary "
             "readers, other callbacks, route handlers, or the connection layer's lifecycle; normal returns only",
    "evidence_class": "production dispatch site under explicit premises (S4; F7 not promoted)",
    "capabilities": {"reused": ["L3a-L3d dispatch", "closed chain", "L1 provider receipt (buf_on_error)"],
                     "new": ["E1 entry-conditioned summaries", "E2 member-disjoint writes (embedded path step, "
                             "declared writes, value formals)", "B1 fix: path facts for a scalar-free interface "
                             "provider"]},
    "keel": {"revision": revision, "configured_header_sha256": config_sha},
    "provider": {**{k: own.get(k) for k in ("function", "status", "source_sha256", "graph_sha256", "contracts_sha256")},
                 "reference": own_r.get("status"), "lean": (own_r.get("witness") or {}).get("verdict")},
    "member_writes": footprints(n),
    "native": {k: n.get(k) for k in ("status", "graph_sha256", "kernel_graph_sha256", "source_sha256",
                                     "contracts_sha256", "trusted_premises", "ensures", "dispatch_providers")},
    "reference": {"status": r.get("status"), "kernel_graph_sha256": r.get("kernel_graph_sha256"),
                  "lean": (r.get("witness") or {}).get("verdict")},
    "controls": controls,
    "checks": checks,
}
(opts.results / "conn_body_error.receipt.json").write_text(json.dumps(receipt, indent=1, sort_keys=True))
if opts.write:
    COMMITTED.parent.mkdir(parents=True, exist_ok=True)
    COMMITTED.write_text(json.dumps(receipt, indent=1, sort_keys=True) + "\n")
failed = [c for c in checks if not c["ok"]]
print("%d/%d production dispatch checks" % (len(checks) - len(failed), len(checks)))
sys.exit(1 if failed else 0)
