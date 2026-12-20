#!/usr/bin/env python3
"""Increment D: S1's combined conditional contract (Keel ee63966 `kl_http_request_body_complete`, unmodified).

The two independently qualified alternatives (A: no connection, Q1; B: a connection, P1, applying S2 by
call_nullable) are produced through both routes, then composed by both independent validators: the native
`crust combine` (re-verifying through the native route) and the reference `src/contracts/combine.py` (re-verifying
through the reference route and Lean). Both must accept and emit byte-identical canonical combined receipts. The
formal composition (`formal/lean/Alternatives.lean`) is compiled and its theorems' axioms audited, with
kernel-checked non-vacuity witnesses for both alternatives.

Controls, each refused by both validators for its intended reason: a missing alternative, duplicate polarity, a
different condition identity, a different condition program point, a different configured function identity, a
stale receipt, a modified receipt, an unqualified receipt, lost S2 provenance, a coordinated receipt corruption.
Combined-receipt corruptions, each rejected by both validators' recomputation (`--check`): a missing branch premise,
a missing branch guarantee, cross-alternative leakage, an unconditional premise, a fabricated allocation identity,
lost provenance, `premises_discharged: true`, an unconditional verdict.

S1 is not promoted by this harness: the combined receipt states verification under conditional premises.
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
ROOT = HERE.parents[1]
SLOTS = {"on_data": 0, "on_complete": 1, "on_error": 2, "destroy": 3}
ACCESSES = [{"level": 0, "member": "read_paused", "within": ["stream"], "access": "read"},
            {"level": 0, "member": "state", "access": "read"},
            {"level": 0, "member": "body_complete_owed", "access": "write"}]
IMPORTS = [{"function": "kl_http_conn_resumed_this_iteration", "argument": 0}]
COND = {"member": "_server_ctx", "designates": "KlHttpConn", "accessor": "kl_http_request_conn"}
S1 = "kl_http_request_body_complete"

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "driver", "crust", "lean", "system", "results"):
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
INCLUDES = [str(configured), *(str(root / d) for d in ("include", "src", "src/protocols/http", "src/protocols/http2",
                                                        "vendor/llhttp"))]
SYSTEM = [str(opts.system)]


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", i]
    for s in SYSTEM:
        out += ["--system", s]
    return out


def write(value, name):
    p = opts.results / name
    p.write_text(json.dumps(value, indent=1) if not isinstance(value, str) else value)
    return p


def native(function, source, path, providers=()):
    run = subprocess.run([str(opts.crust), "verify", "--function", function, "--contracts", str(path), *config(),
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=3600)
    return run.stdout


def reference(function, source, path, providers=()):
    run = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", function, "--contracts",
                          str(path), "--lean", str(opts.lean), *config(),
                          *sum((["--provider", p] for p in providers), [])],
                         capture_output=True, text=True, timeout=7200)
    lines = run.stdout.strip().splitlines()
    return (lines[-1] + "\n") if lines else "{}\n"


def pin_of(i, function, receipt):
    return dict(id=i, function=function, linkage="internal", source_sha256=receipt.get("source_sha256"),
                graph_sha256=receipt.get("graph_sha256"), contract_sha256=receipt.get("effective_contracts_sha256"))


# ---- the dispatch provider, S2 and the two alternatives' contracts (as platform/production-keel-s1)
base = json.loads((HERE / "keel/buf_on_complete.json").read_text())
prov = json.loads(json.dumps(next(r for r in base if r["function"] == "buf_on_complete")))
prov["entry"]["interface"] = {"slots": SLOTS}
rest = [r for r in base if r["function"] != "buf_on_complete"]
own = json.loads(native("buf_on_complete", root / PROVIDER, write(rest + [prov], "provider.contracts.json")))
P1 = pin_of(1, "buf_on_complete", own)
s2 = json.loads(json.dumps(prov))
s2["function"], s2["result"] = "conn_body_complete", {"scalar": True}
s2["entry"].update(imports=IMPORTS, interface={"slots": SLOTS, "providers": [P1], "factory": "kl_http_body_reader_buffer"},
                   path={"steps": [{"member": "body_reader", "within": ["req"]}], "nullable": True}, accesses=ACCESSES)
S2_UNITS = ["1=%s" % (root / PROVIDER)]
s2_own = json.loads(native("conn_body_complete", root / CALLER, write(rest + [prov, s2], "s2.contracts.json"), S2_UNITS))
P2 = pin_of(2, "conn_body_complete", s2_own)
P2.pop("id")


def alternative(which, condition=None, nullable_pin=True):
    r = json.loads(json.dumps(prov))
    r["function"], r["linkage"], r["result"] = S1, "external", {"void": True}
    if which == "A":
        r["entry"].update(interface={"slots": SLOTS, "providers": [P1], "factory": "kl_http_body_reader_buffer"},
                          path={"steps": [{"member": "body_reader"}], "nullable": True},
                          condition=condition or dict(COND, null=True))
        return rest + [prov, r], S2_UNITS
    r["entry"].update(interface={"slots": SLOTS, "factory": "kl_http_body_reader_buffer"},
                      path={"steps": [dict(COND), {"member": "body_reader", "within": ["req"]}], "nullable": True},
                      accesses=[dict(a, level=1) for a in ACCESSES],
                      calls=[dict(P2, id=2, argument=1, **({"nullable": True} if nullable_pin else {}))],
                      condition=condition or dict(COND, null=False))
    return rest + [prov, s2, r], ["2=%s" % (root / CALLER), *S2_UNITS]


ALT = {}
for which in ("A", "B"):
    rows, provs = alternative(which)
    cp = write(rows, "s1%s.contracts.json" % which)
    np_ = write(native(S1, root / CALLER, cp, provs), "s1%s.native.json" % which)
    rp = write(reference(S1, root / CALLER, cp, provs), "s1%s.reference.json" % which)
    n, r = json.loads(np_.read_text()), json.loads(rp.read_text())
    check("alternative %s: native_verified and verified_with_trust (Lean accepted)" % which,
          n.get("status") == "native_verified" and r.get("status") == "verified_with_trust" and
          (r.get("witness") or {}).get("verdict") == "accepted", [n.get("reason"), r.get("reason")])
    ALT[which] = {"contracts": str(cp), "providers": provs, "native_receipt": str(np_), "reference_receipt": str(rp)}

REQUEST = {"function": S1, "source": str(root / CALLER),
           "configuration": {"includes": INCLUDES, "systems": SYSTEM, "defines": []},
           "alternatives": [ALT["A"], ALT["B"]]}


def validators(request, name, check_files=None):
    """Both validators on one request: (native output, reference output)."""
    rq = write(request, name + ".request.json")
    tail = ["--check", *map(str, check_files)] if check_files is not None else []
    n = subprocess.run([str(opts.crust), "combine", str(rq), *tail], capture_output=True, text=True, timeout=7200)
    p = subprocess.run([sys.executable, str(ROOT / "src/contracts/combine.py"), str(rq), "--driver", str(opts.driver),
                        "--lean", str(opts.lean), *tail], capture_output=True, text=True, timeout=14400)
    return n.stdout, p.stdout


# ---- the combined receipt, by both validators
nat_out, ref_out = validators(REQUEST, "s1")
write(nat_out, "s1.combined.native.json")
write(ref_out, "s1.combined.reference.json")
check("both validators accept S1's two alternatives and emit byte-identical canonical combined receipts",
      bool(nat_out) and nat_out == ref_out and '"refused"' not in nat_out,
      [nat_out[:200], ref_out[:200]])
combined = json.loads(nat_out) if nat_out and '"refused"' not in nat_out else {}
alts = combined.get("alternatives") or [{}, {}]
check("the combined receipt: one function (name, unit, compiler, profile), one source-bound condition at one program "
      "point (the entry read through kl_http_request_conn, tested by the next statement), the null/non-null partition",
      combined.get("function", {}).get("name") == S1 and combined.get("condition", {}).get("accessor") ==
      "kl_http_request_conn" and combined.get("condition", {}).get("partition") == ["null", "non-null"] and
      [a.get("condition") for a in alts] == ["null", "non-null"], combined.get("condition"))
check("every premise and guarantee is stated under its alternative's condition (none unconditionally); each "
      "alternative's premises are exactly its own receipt's",
      all(all(x.startswith("under req->_server_ctx %s NULL: " % ("==" if a.get("condition") == "null" else "!="))
              for x in a.get("premises", []) + a.get("guarantees", [])) for a in alts) and
      [len(a.get("premises", [])) for a in alts] ==
      [len(json.loads(Path(ALT[w]["native_receipt"]).read_text()).get("trusted_premises") or []) for w in ("A", "B")])
check("B carries S2's transitive premises with their provenance (W1 body_complete_owed, C1 the import); A has none",
      not alts[0].get("provenance") and len(alts[1].get("provenance") or []) >= 2 and
      any("instantiated key W1" in x for x in alts[1].get("provenance") or []) and
      any("instantiated key C1" in x for x in alts[1].get("provenance") or []))
check("premises_discharged is false; the verdict is verification under conditional premises (S1 not promoted)",
      combined.get("premises_discharged") is False and combined.get("verdict") == "verified_under_conditional_premises")
check("the combined receipt binds the exact component receipts (their digests)",
      [a.get("native_receipt_sha256") for a in alts] ==
      [hashlib.sha256(Path(ALT[w]["native_receipt"]).read_bytes()).hexdigest() for w in ("A", "B")])

# ---- the formal composition: compiled, axioms audited, non-vacuity for both alternatives
work = opts.results / "lean"
work.mkdir(exist_ok=True)
(work / "Alternatives.lean").write_text((ROOT / "formal/lean/Alternatives.lean").read_text())
built = subprocess.run([str(opts.lean), "Alternatives.lean", "-o", "Alternatives.olean"], cwd=work,
                       capture_output=True, text=True, timeout=1800)
names = re.findall(r"^theorem (\S+)", (ROOT / "formal/lean/Alternatives.lean").read_text(), re.M)
(work / "Ax.lean").write_text("import Alternatives\n" + "".join("#print axioms CRust.Alternatives.%s\n" % n
                                                                 for n in names))
import os  # noqa: E402
lib = subprocess.run([str(opts.lean), "--print-libdir"], capture_output=True, text=True).stdout.strip()
ax = subprocess.run([str(opts.lean), "Ax.lean"], cwd=work, capture_output=True, text=True, timeout=1800,
                    env={**os.environ, "LEAN_PATH": "%s:%s" % (work, lib)}).stdout
check("Alternatives.lean compiles; every theorem audited, none depending on sorryAx, Classical.choice or "
      "ofReduceBool (%d theorems)" % len(names),
      built.returncode == 0 and len(re.findall(r"'CRust\.Alternatives\.", ax)) == len(names) and
      not any(a in ax for a in ("sorryAx", "Classical.choice", "ofReduceBool")), ax[-400:])
check("kernel-checked non-vacuity for both alternatives (nonvacuous_A, nonvacuous_B), no leakage, no inferred "
      "identity and no premise discharge (leak_free, no_identity, premises_not_discharged)",
      all(("CRust.Alternatives.%s'" % n) in ax for n in ("nonvacuous_A", "nonvacuous_B", "leak_free", "no_identity",
                                                          "premises_not_discharged")))


# ---- component controls (each refused by both validators, for its intended reason)
def edited(which, kind, fn):
    """A copy of alternative `which`'s receipt of `kind` (native|reference) edited by fn."""
    data = json.loads(Path(ALT[which][kind + "_receipt"]).read_text())
    fn(data)
    p = write(data, "edited-%s-%s-%s.json" % (which, kind, hashlib.sha256(json.dumps(data).encode()).hexdigest()[:8]))
    return str(p)


def with_alt(which, **changes):
    a = dict(ALT[which])
    a.update(changes)
    return a


def drop_inherited(d, key):
    d[key] = [p for p in d.get(key) or [] if "[inherited via the direct call of" not in p]


unq_rows, unq_provs = alternative("B", nullable_pin=False)
unq_cp = write(unq_rows, "unqualified.contracts.json")
unq_native = write(native(S1, root / CALLER, unq_cp, unq_provs), "unqualified.native.json")
wrong_cond = json.loads(Path(ALT["B"]["contracts"]).read_text())
for r in wrong_cond:
    if r.get("function") == S1:
        r["entry"]["condition"] = dict(r["entry"]["condition"], member="body_reader")
wrong_cond_cp = write(wrong_cond, "wrong-condition.contracts.json")
variant_text = (root / CALLER).read_text().replace("    if (!c) {", "    if (!c && req) {", 1)
variant = write(variant_text, "variant_http_connection.c")
variant_sha = hashlib.sha256(variant.read_bytes()).hexdigest()


def bind_variant(d):
    d["source_sha256"] = variant_sha


CONTROLS = [
    ("a missing alternative", dict(REQUEST, alternatives=[ALT["A"]]), "exactly two alternatives"),
    ("duplicate polarity (A twice)", dict(REQUEST, alternatives=[ALT["A"], ALT["A"]]), "not complementary"),
    ("a different condition identity (another member in B's condition)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt("B", contracts=str(wrong_cond_cp))]),
     "not the same source-bound value"),
    ("a different condition program point (the source's test changed; both receipts rebound to it)",
     dict(REQUEST, source=str(variant), alternatives=[
         with_alt("A", native_receipt=edited("A", "native", bind_variant)),
         with_alt("B", native_receipt=edited("B", "native", bind_variant))]), "program point"),
    ("a different configured function identity (B's native receipt under another profile)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt("B", native_receipt=edited(
         "B", "native", lambda d: d.__setitem__("profile", dict(d.get("profile") or {}, flags=["-DOTHER"]))))]),
     "not the same configured function"),
    ("a stale receipt (B's native receipt bound to another unit)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt("B", native_receipt=edited(
         "B", "native", lambda d: d.__setitem__("source_sha256", "0" * 64)))]), "stale"),
    ("a modified receipt (a premise dropped from B's native receipt)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt("B", native_receipt=edited(
         "B", "native", lambda d: d.__setitem__("trusted_premises", d["trusted_premises"][1:])))]), "disagree"),
    ("an unqualified receipt (B without its nullable pin: refused)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt("B", native_receipt=str(unq_native))]),
     "not a qualified verification"),
    ("lost S2 provenance (the inherited premises dropped from both of B's receipts)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt(
         "B", native_receipt=edited("B", "native", lambda d: drop_inherited(d, "trusted_premises")),
         reference_receipt=edited("B", "reference", lambda d: drop_inherited(d, "requires")))]),
     "transitive provenance is incomplete"),
    ("a coordinated receipt corruption (a non-inherited premise dropped consistently from both of B's receipts)",
     dict(REQUEST, alternatives=[ALT["A"], with_alt(
         "B", native_receipt=edited("B", "native", lambda d: d.__setitem__("trusted_premises", d["trusted_premises"][1:])),
         reference_receipt=edited("B", "reference", lambda d: d.__setitem__("requires", d["requires"][1:])))]),
     "does not reproduce"),
]
controls = []
for k, (label, request, reason) in enumerate(CONTROLS):
    n_out, p_out = validators(request, "control-%d" % k)
    n_ref, p_ref = (json.loads(n_out).get("refused") if n_out else None), (json.loads(p_out).get("refused")
                                                                           if p_out else None)
    check("control, %s: refused by both validators (%s)" % (label, reason),
          bool(n_ref) and bool(p_ref) and reason in n_ref and reason in p_ref, [n_ref, p_ref])
    controls.append({"control": label, "native": n_ref, "reference": p_ref})


# ---- combined-receipt corruptions: each rejected by both validators' recomputation
def corrupt(fn):
    data = json.loads(json.dumps(combined))
    try:
        fn(data)
    except (KeyError, IndexError):  # no combined receipt to corrupt (already a failed check above)
        data = {"corrupted": True}
    return data


LEAK = "the request reader and the connection reader are the same allocation"
CORRUPTIONS = [
    ("a missing branch premise (B)", lambda d: d["alternatives"][1].__setitem__(
        "premises", d["alternatives"][1]["premises"][1:])),
    ("a missing branch guarantee (A)", lambda d: d["alternatives"][0].__setitem__(
        "guarantees", d["alternatives"][0]["guarantees"][1:])),
    ("cross-alternative leakage (a premise of B under A's condition)", lambda d: d["alternatives"][0]["premises"].append(
        d["alternatives"][1]["premises"][0].replace("!= NULL", "== NULL", 1))),
    ("an unconditional premise", lambda d: d["alternatives"][1]["premises"].__setitem__(
        0, d["alternatives"][1]["premises"][0].split(": ", 1)[1])),
    ("a fabricated allocation identity", lambda d: d["alternatives"][1]["guarantees"].append(
        "under req->_server_ctx != NULL: " + LEAK)),
    ("lost S2 provenance in the combined receipt", lambda d: d["alternatives"][1].__setitem__("provenance", [])),
    ("premises_discharged: true", lambda d: d.__setitem__("premises_discharged", True)),
    ("an unconditional verdict", lambda d: d.__setitem__("verdict", "verified")),
]
files = []
for k, (label, fn) in enumerate(CORRUPTIONS):
    files.append(write(corrupt(fn), "corrupt-%d.combined.json" % k))
files.append(write(combined, "genuine.combined.json"))
n_out, p_out = validators(REQUEST, "check", files)
n_chk = {x["file"]: x["matches"] for x in (json.loads(n_out).get("checked") if n_out else [])}
p_chk = {x["file"]: x["matches"] for x in (json.loads(p_out).get("checked") if p_out else [])}
for k, (label, _) in enumerate(CORRUPTIONS):
    f = "corrupt-%d.combined.json" % k
    check("combined-receipt corruption, %s: rejected by both validators' recomputation" % label,
          n_chk.get(f) is False and p_chk.get(f) is False, [n_chk.get(f), p_chk.get(f)])
check("the genuine combined receipt: matched by both validators' recomputation",
      n_chk.get("genuine.combined.json") is True and p_chk.get("genuine.combined.json") is True)

write({"combined": combined, "controls": controls, "checks": checks, "keel": {"revision": revision,
       "configured_header_sha256": config_sha}}, "s1.alternatives.receipt.json")
failed = [c["check"] for c in checks if not c["ok"]]
print("%d/%d S1 combined-contract checks" % (len(checks) - len(failed), len(checks)))
sys.exit(1 if failed else 0)
