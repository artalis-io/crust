#!/usr/bin/env python3
"""L3c qualification: bounded cross-translation-unit dispatch from source, by both routes.

A caller unit dispatches through its receiver's interface slot (`self->feed(self, data, len) < 0`); the
provider is an internal-linkage definition in another unit, pinned by the caller's contract (function,
linkage, its unit's content digest, its verified graph's digest) and supplied by `--provider 0=PATH`.
Each route verifies the provider in its own unit under the caller's configuration, checks the bounded
binding (pins, compiler and configuration, definition and linkage, the shared header's identity, the
slot's canonical type, the configured layout and table) and embeds only then its graph for the kernel.

The pins are the provider's own native receipt's (its qualified evidence). Accepted callers must agree
across the routes on the caller graph, the kernel graph and the binding checks; refusals on the reason.

Synthetic units over the synthetic bounded buffer (LimitBuf, struct vbase); not production evidence.
"""
import argparse
import concurrent.futures
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--crust", required=True)
parser.add_argument("--driver", required=True, help="the qualified route (crust-contracts)")
parser.add_argument("--lean", required=True)
parser.add_argument("--system", required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
parser.add_argument("--jobs", type=int, default=4)
parser.add_argument("--clang", required=True)
parser.add_argument("--audit", required=True)
parser.add_argument("--correspondence-only", action="store_true",
                    help="development: the correspondence controls alone (not a qualification run)")
opts = parser.parse_args()

here = Path(__file__).resolve().parent
root = here.parents[2]
T = root / "tests/contracts"
INCLUDES = [T / "entry_scalars/include", T / "consumed_records/include", T / "typed_instances/include",
            T / "receiver_resize/include", here / "include"]
FIX = here / "fixtures"
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
opts.work.mkdir(parents=True, exist_ok=True)
opts.results.mkdir(parents=True, exist_ok=True)

pool = json.loads((T / "typed_instances/interfaces.json").read_text())["pool"]
R = json.loads((T / "receiver_resize/interfaces.json").read_text())["pool_realloc"]
R5 = dict(R, parameter=dict(R["parameter"], preserves="prefix"))
REL = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
SOURCE = {"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": True, "unshared": True}
SLOTS = {"feed": 0, "destroy": 1}
ZERO = "0" * 64


def entry(container):
    return dict(container=container, first_member="base", alignment=8, descriptor="alloc", owned="data",
                nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                exit_relations=REL, initialized="len")


def row(name, linkage, iface, container):
    return {"function": name, "linkage": linkage, "evidence": "definition",
            "permissions": [{"parameter": 0, "permission": "exclusive"}], "effects": [], "result": {"scalar": True},
            "entry": dict(entry(container), interface=iface), "inputs": [SOURCE, {"parameter": 2, "kind": "size"}]}


PATH = {"steps": [{"member": "data", "designates": "Session"}, {"member": "current"}, {"member": "reader"}],
        "nullable": True}


def scoped(rows, selected):
    """The harness's own unit scoping (independent of both routes'): a pinned provider's row binds only in its
    unit's run; a row pinning providers binds only outside it."""
    def pins(r):
        return ((r.get("entry") or {}).get("interface") or {}).get("providers")
    pinned = {p["function"] for r in rows for p in (pins(r) or [])}
    return [r for r in rows if not ((r["function"] in pinned and r["function"] != selected) or
                                    (pins(r) and selected in pinned and r["function"] != selected))]


def contracts(label, pins, container="LimitBuf", caller="forward", path=None, mode="exclusive", substitute=False,
              duplicate=False, caller_name=None, accesses=None, values=None, imports=None):
    """The pool and resize interfaces, the provider's row and the caller's (L3d: with an access path, its
    interface imported from the factory `reader_create`)."""
    iface = {"slots": SLOTS, **({"providers": pins} if pins is not None else {}),
             **({"factory": "reader_create"} if path else {})}
    callerRow = row(caller, "external", iface, container)
    if path:
        callerRow["entry"]["path"] = path
        callerRow["permissions"] = [{"parameter": 0, "permission": mode}]
    if accesses is not None:  # E2: declared member writes of path objects, and value formals
        callerRow["entry"]["accesses"] = accesses
    if values is not None:
        callerRow["entry"]["values"] = values
    if imports is not None:  # S2: imported read-only calls of a path object
        callerRow["entry"]["imports"] = imports
    if caller_name:
        callerRow["function"] = caller_name
    release = json.loads(json.dumps(pool))
    if substitute:  # another release interface: the provider never releases, so its graph is unchanged
        for r in release:
            if r["function"] == "pool_free":
                r["parameter"] = dict(r["parameter"], base=2, size=1)
    provider = row("feed_impl", "internal", {"slots": SLOTS}, container)
    rows = release + [R5, provider, *([provider] if duplicate else []), callerRow]
    path = opts.work / ("contracts-" + hashlib.sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path


def config(defines=()):
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    out += ["--system", opts.system]
    for d in defines:
        out += ["-D", d]
    return out


def native(function, source, path, providers=(), defines=()):
    run = subprocess.run([opts.crust, "verify", "--function", function, "--contracts", str(path), *config(defines),
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def reference(function, source, path, providers=(), defines=()):
    run = subprocess.run([opts.driver, "--source", str(source), "--admit-function", function, "--contracts", str(path),
                          "--lean", opts.lean, *config(defines), *sum((["--provider", p] for p in providers), [])],
                         capture_output=True, text=True, timeout=7200)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def pin_of(unit, container="LimitBuf"):
    """The provider's qualified evidence: its own native receipt, in its own unit (the caller's row is
    outside that unit: placeholder pins scope it out; the provider's graph does not depend on them)."""
    path = contracts("pin:" + str(unit), [dict(id=0, function="feed_impl", linkage="internal", source_sha256=ZERO,
                                               graph_sha256=ZERO, contract_sha256=ZERO)], container)
    r = native("feed_impl", unit, path)
    return r, dict(id=0, function="feed_impl", linkage="internal", source_sha256=r.get("source_sha256") or ZERO,
                   graph_sha256=r.get("graph_sha256") or ZERO,
                   contract_sha256=r.get("effective_contracts_sha256") or ZERO)


A, B, C, CP, D, E = (FIX / "a/reader.c", FIX / "b/reader.c", FIX / "c/reader.c", FIX / "c/plain.c",
                     FIX / "d/reader.c", FIX / "e/reader.c")
pins = {}
for unit, container in ((A, "LimitBuf"), (B, "LimitBuf"), (C, "SkewBuf"), (CP, "SkewBuf"), (D, "LimitBuf"),
                        (E, "LimitBuf")):
    receipt, pins[unit] = pin_of(unit, container)
    print("provider %-12s %-16s source %s graph %s" % (unit.relative_to(FIX), receipt.get("status"),
                                                       pins[unit]["source_sha256"][:12], pins[unit]["graph_sha256"][:12]))
need_verified = {A, B, C, CP, D}
bad = [u for u in need_verified if pins[u]["graph_sha256"] == ZERO]
if bad:
    print("FAIL providers not verified in their own units:", bad)
    sys.exit(1)

BIND = "cross-TU binding of provider 0: "
CASES = [
    # (label, caller, pins, providers, container, defines, expected status (accept/refuse), expected reason)
    ("the caller over unit A's provider, pinned to A", "forward.c", [pins[A]], ["0=%s" % A], "LimitBuf", (),
     "accept", None),
    ("a caller unit defining its own static feed_impl: never resolved by name", "forward_static.c", [pins[A]],
     ["0=%s" % A], "LimitBuf", (), "accept", None),
    ("unit B's same-named static, pinned to B: its own evidence", "forward.c", [pins[B]], ["0=%s" % B], "LimitBuf",
     (), "accept", None),
    ("A's pin, B's unit supplied: same static name, another unit", "forward.c", [pins[A]], ["0=%s" % B], "LimitBuf",
     (), "refuse", BIND + "its unit is the pinned one (content sha256 %s)" % pins[A]["source_sha256"]),
    ("A's unit with B's graph pinned: receipt substitution", "forward.c",
     [dict(pins[A], graph_sha256=pins[B]["graph_sha256"])], ["0=%s" % A], "LimitBuf", (), "refuse",
     BIND + "its verified graph is the pinned qualified one (sha256 %s)" % pins[B]["graph_sha256"]),
    ("A's unit with B's unit digest pinned: unit substitution", "forward.c",
     [dict(pins[A], source_sha256=pins[B]["source_sha256"])], ["0=%s" % A], "LimitBuf", (), "refuse",
     BIND + "its unit is the pinned one (content sha256 %s)" % pins[B]["source_sha256"]),
    ("external linkage pinned for a static definition", "forward.c", [dict(pins[A], linkage="external")],
     ["0=%s" % A], "LimitBuf", (), "refuse", BIND + "its definition is in its own unit with the pinned linkage (external)"),
    ("no provider pinned", "forward.c", None, ["0=%s" % A], "LimitBuf", (), "refuse", None),
    ("pinned, but no unit supplied", "forward.c", [pins[A]], [], "LimitBuf", (), "refuse",
     "no translation unit supplied for dispatch provider 0"),
    ("a unit supplied for a provider the caller does not dispatch", "forward.c", [pins[A]],
     ["0=%s" % A, "1=%s" % B], "LimitBuf", (), "refuse", None),
    ("layout mismatch: the provider unit configures the shared header differently", "forward_skew.c", [pins[C]],
     ["0=%s" % C], "SkewBuf", (), "refuse", BIND + "the configured record layout and interface table agree"),
    ("the same shared header without the skew: layouts agree", "forward_skew.c", [pins[CP]], ["0=%s" % CP],
     "SkewBuf", (), "accept", None),
    ("configuration mismatch: the caller's configuration changes the pinned provider's graph", "forward_skew.c",
     [pins[CP]], ["0=%s" % CP], "SkewBuf", ("DS_SKEWED_LAYOUT=1",), "refuse",
     BIND + "its verified graph is the pinned qualified one (sha256 %s)" % pins[CP]["graph_sha256"]),
    ("a provider whose canonical signature differs from the slot's", "forward.c", [pins[D]], ["0=%s" % D],
     "LimitBuf", (), "refuse", BIND + "the slot's canonical type and calling convention are the definition's"),
    ("a provider not verified in its own unit", "forward.c", [pins[E]], ["0=%s" % E], "LimitBuf", (), "refuse",
     None),
    ("the receiver through a local alias (an access path outside L3c)", "forward_alias.c", [pins[A]], ["0=%s" % A],
     "LimitBuf", (), "refuse", None),
    ("the slot of one record with another as receiver", "forward_other.c", [pins[A]], ["0=%s" % A], "LimitBuf", (),
     "refuse", None),
    ("the receiver formal reassigned before the call", "forward_reassigned.c", [pins[A]], ["0=%s" % A], "LimitBuf",
     (), "refuse", None),
    ("the dispatch result stored and returned", "forward_result.c", [pins[A]], ["0=%s" % A], "LimitBuf", (),
     "refuse", None),
]
# L3 review: the provider's contract identity and the unit scoping of contract rows.
SCOPE_CASES = [
    ("a substituted contract (another release interface) with the provider's graph unchanged", "forward.c",
     dict(substitute=True), "refuse", None),
    ("duplicate rows for the provider", "forward.c", dict(duplicate=True), "refuse", None),
    ("a caller and a provider of one name (rows ambiguous)", "forward_samename.c", dict(caller_name="feed_impl"),
     "refuse", None),
]
CASES += [(label, fixture, [pins[A]], ["0=%s" % A], "LimitBuf", (), expected, reason, extra)
          for label, fixture, extra, expected, reason in SCOPE_CASES]

# L3d: a receiver reached by a stable read-only access path from formal 0 (an explicitly designated void *
# member, a request pointer, the nullable reader), its interface imported from the factory's export.
P = dict(caller="path_forward", path=PATH)
PATH_CASES = [
    ("the access path through locals, the nullable root tested", "path_forward.c", P, "accept", None),
    ("the access path read in full at each use", "path_inline.c", P, "accept", None),
    ("the root premised non-null, the test kept", "path_forward.c", dict(P, path=dict(PATH, nullable=False)),
     "accept", None),
    ("an explicit cast of the void * member", "path_cast.c", P, "refuse", None),
    ("an intermediate path object written", "path_write.c", P, "refuse", None),
    ("a path local reassigned between the test and the dispatch", "path_reassigned.c", P, "refuse", None),
    ("a path local's address escapes", "path_escape.c", P, "refuse", None),
    ("a volatile path local", "path_volatile.c", P, "refuse", None),
    ("the incorrect designation of the void * member", "path_forward.c",
     dict(P, path=dict(PATH, steps=[{"member": "data", "designates": "Request"}, *PATH["steps"][1:]])), "refuse",
     None),
    ("an invalid intermediate object (a non-pointer member)", "path_forward.c",
     dict(P, path=dict(PATH, steps=[{"member": "flags"}, *PATH["steps"][1:]])), "refuse", None),
    ("a nullable receiver dispatched without its null test", "path_untested.c", P, "reject", None),
    ("the dispatch on the null alternative (the test inverted)", "path_null_branch.c", P, "reject", None),
    ("the imported interface without the provider's permission (a shared loan)", "path_forward.c",
     dict(P, mode="shared"), "reject", None),
]
CASES += [(label, fixture, [pins[A]], ["0=%s" % A], "LimitBuf", (), expected, reason, extra)
          for label, fixture, extra, expected, reason in PATH_CASES]

# E2: member-disjoint writes of a path object: the receiver through the embedded request `c->req.reader`; the
# declared integer members written with a literal or the value formal; each written member's configured bytes
# disjoint from the path member's. Refused: undeclared writes, other values, other places, unions, bit-fields,
# packed records, casts, escaping addresses, compound writes, the path member itself, other uses of the value.
WPATH = {"steps": [{"member": "reader", "within": ["req"]}], "nullable": True}
WACC = [{"level": 0, "member": "cut", "access": "write"}, {"level": 0, "member": "status", "access": "write"}]
W = dict(caller="conn_feed", path=WPATH, accesses=WACC, values=[3])
WRITE_CASES = [
    ("E2: two declared member writes, then the dispatch through the embedded member", "member_write.c", W,
     "accept", None),
    ("E2: a negated literal and a parenthesized value formal", "member_write_negative.c", W, "accept", None),
    ("E2: a declared write after the dispatch", "member_write_after.c", W, "accept", None),
    ("E2: an undeclared write (status written, not declared)", "member_write.c", dict(W, accesses=WACC[:1]),
     "refuse", None),
    ("E2: the value formal not declared", "member_write.c", dict(W, values=None), "refuse", None),
    ("E2: a write declared on a level the path does not have", "member_write.c",
     dict(W, accesses=[WACC[0], dict(WACC[1], level=1)]), "refuse", None),
    ("E2: the path member itself declared as a write", "member_write.c",
     dict(W, accesses=WACC + [{"level": 0, "member": "reader", "within": ["req"], "access": "write"}]), "refuse",
     None),
    ("E2: the embedded member undeclared on the path step", "member_write.c",
     dict(W, path={"steps": [{"member": "reader"}], "nullable": True}), "refuse", None),
    ("E2: a write through another pointer (an escaping address)", "member_write_pointer.c", W, "refuse", None),
    ("E2: a written value read from another member", "member_write_read.c", W, "refuse", None),
    ("E2: a compound write", "member_write_compound.c", W, "refuse", None),
    ("E2: the path member written", "member_write_path.c", W, "refuse", None),
    ("E2: a declared member written through a cast", "member_write_cast.c", W, "refuse", None),
    ("E2: the value formal also used as a condition", "member_write_value_use.c", W, "refuse", None),
    ("E2: a bit-field written", "member_write_bitfield.c",
     dict(W, accesses=[{"level": 0, "member": "flag", "access": "write"}, WACC[1]]), "refuse", None),
    ("E2: a union member written", "member_write_union.c",
     dict(W, accesses=[{"level": 0, "member": "cut", "within": ["u"], "access": "write"}], values=None), "refuse",
     None),
    ("E2: a member of a packed record written", "member_write_packed.c", dict(W, accesses=WACC[:1], values=None),
     "refuse", None),
]
CASES += [(label, fixture, [pins[A]], ["0=%s" % A], "LimitBuf", (), expected, reason, extra)
          for label, fixture, extra, expected, reason in WRITE_CASES]

# S2: unmodelled conditions: declared reads (unconstrained, conditions only) and an imported read-only call
# (`sconn_resumed`, a premised contract) make one nondeterministic choice; both successors verified.
SACC = [{"level": 0, "member": "paused", "access": "read"}, {"level": 0, "member": "state", "access": "read"},
        {"level": 0, "member": "cut", "access": "write"}]
SIMP = [{"function": "sconn_resumed", "argument": 0}]
S = dict(caller="conn_cond", path=WPATH, accesses=SACC, imports=SIMP)
COND_CASES = [
    ("S2: an unmodelled condition over declared reads and an imported call", "cond_forward.c", S, "accept", None),
    ("S2: a negated conjunction with an enumerator inequality", "cond_negated.c", S, "accept", None),
    ("S2: a read undeclared (state)", "cond_forward.c", dict(S, accesses=[SACC[0], SACC[2]]), "refuse", None),
    ("S2: the imported call undeclared", "cond_forward.c", dict(S, imports=None), "refuse", None),
    ("S2: an import of a function that is not an int query (sconn_touch)", "cond_forward.c",
     dict(S, imports=[{"function": "sconn_touch", "argument": 0}]), "refuse", None),
    ("S2: a condition calling a function that is not imported", "cond_undeclared_call.c", S, "refuse", None),
    ("S2: a volatile member read", "cond_volatile.c",
     dict(S, accesses=[{"level": 0, "member": "vol", "access": "read"}, SACC[2]]), "refuse", None),
    ("S2: a declared read used as a written value", "cond_read_value.c", S, "refuse", None),
    ("S2: a declared read stored in a local", "cond_read_local.c", S, "refuse", None),
    ("S2: an imported result stored in a local", "cond_import_local.c", S, "refuse", None),
    ("S2: an imported call with an alias of the path object", "cond_import_alias.c", S, "refuse", None),
    ("S2: a condition mixing the receiver null test with a declared read", "cond_mixed.c", S, "refuse", None),
    ("S2: a comparison of two declared reads", "cond_nonconstant.c", S, "refuse", None),
]
CASES += [(label, fixture, [pins[A]], ["0=%s" % A], "LimitBuf", (), expected, reason, extra)
          for label, fixture, extra, expected, reason in COND_CASES]
CASES = [c if len(c) == 9 else (*c, {}) for c in CASES]

ACCEPT = {"native": "native_verified", "reference": "verified_with_trust"}


def run_case(case):
    label, caller, case_pins, providers, container, defines, expected, reason, extra = case
    path = contracts(label, case_pins, container, **extra)
    out = {}
    for name, route in (("native", native), ("reference", reference)):
        out[name] = route(extra.get("caller_name") or extra.get("caller", "forward"), FIX / caller, path, providers,
                          defines)
    return case, out


failures = 0
records = []
with concurrent.futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool_:
    for case, out in pool_.map(run_case, [] if opts.correspondence_only else CASES):
        label, caller, case_pins, providers, container, defines, expected, reason, extra = case
        n, r = out["native"], out["reference"]
        problems = []
        for name, x in (("native", n), ("reference", r)):
            accepted = x.get("status") == ACCEPT[name]
            if accepted != (expected == "accept"):
                problems.append("%s %s: %s" % (name, x.get("status"), (x.get("reason") or "")[:200]))
            if expected == "reject" and x.get("status") != "rejected":
                problems.append("%s %s (expected rejected): %s" % (name, x.get("status"), (x.get("reason") or "")[:160]))
            if expected == "refuse" and x.get("status") != "unsupported":
                problems.append("%s refused as %s (expected unsupported)" % (name, x.get("status")))
            if expected == "refuse" and reason and (x.get("reason") or "").strip() != reason:
                problems.append("%s reason %r" % (name, (x.get("reason") or "")[:200]))
        if expected == "accept" and not problems:
            nc, rc = n.get("source_correspondence") or {}, r.get("source_correspondence") or {}
            if n.get("graph_sha256") != rc.get("graph_sha256"):
                problems.append("caller graphs differ between routes")
            if n.get("kernel_graph_sha256") != r.get("kernel_graph_sha256") or not n.get("kernel_graph_sha256"):
                problems.append("kernel graphs (with the embedded provider) differ between routes")
            strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
            if strip(n.get("dispatch_providers")) != strip(r.get("dispatch_providers")):
                problems.append("dispatch provider bindings differ between routes")
            if extra.get("accesses"):  # E2: the same checked footprints, each disjoint from the path member
                fp = [((x.get("source_correspondence") or {}).get("borrowed_record") or {}).get("member_writes")
                      for x in (n, r)]
                writes = [a for a in extra["accesses"] if a["access"] == "write"]  # reads have no footprint
                if fp[0] != fp[1] or not fp[0] or len(fp[0]) != len(writes) or not all(
                        w["offset"] + w["size"] <= w["path_offset"] or w["path_offset"] + w["path_size"] <= w["offset"]
                        for w in fp[0]):
                    problems.append("member-write footprints differ or are missing: %s" % json.dumps(fp)[:200])
            if "dispatch_binding" not in (n.get("phases") or {}):
                problems.append("native dispatch binding phase not recorded")
            # The effective contract scope, recomputed here independently of both routes: the caller's and the
            # provider's (from the binding), each the digest of its unit-scoped normalized rows.
            from function_effects import normalize as _normalize
            rows = [_normalize(r) for r in json.loads(contracts(label, case_pins, container, **extra).read_text())]
            fn = extra.get("caller_name") or extra.get("caller", "forward")
            def digest(rs):
                return hashlib.sha256(json.dumps(rs, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            def scope_of(rs, selected):
                def pins(r):
                    return (((r.get("parameter") or {}) if isinstance(r.get("parameter"), dict) else {})
                            .get("interface") or {}).get("providers")
                pinned = {q["function"] for r in rs for q in (pins(r) or [])}
                return [r for r in rs if not ((r["function"] in pinned and r["function"] != selected) or
                                              (pins(r) and selected in pinned and r["function"] != selected))]
            want_caller, want_provider = digest(scope_of(rows, fn)), digest(scope_of(rows, "feed_impl"))
            if not (n.get("effective_contracts_sha256") == r.get("effective_contracts_sha256") == want_caller):
                problems.append("caller effective contract scope differs")
            if not all(x.get("effective_contracts_sha256") == want_provider
                       for x in (n.get("dispatch_providers") or []) + (r.get("dispatch_providers") or [])):
                problems.append("provider effective contract scope differs")
        # Clang's diagnostic summary ("N error(s) generated.") is how each route captured the compiler's stream,
        # not part of the refusal: it is dropped before the comparison.
        def bare(x):
            return re.sub(r"\n?\d+ errors? generated\.\s*$", "", (x or "").strip()).strip()
        if expected in ("refuse", "reject") and not reason and not problems and \
                bare(n.get("reason")) != bare(r.get("reason")) and \
                not (n.get("reason", "").startswith("Clang rejected") and r.get("reason", "")):
            problems.append("refusal reasons differ: native %r, reference %r" % (n.get("reason", "")[:160],
                                                                                r.get("reason", "")[:160]))
        failures += bool(problems)
        print(("FAIL " if problems else "ok   ") + label + ": native " + str(n.get("status")) + ", reference " +
              str(r.get("status")) + ("" if not problems else " -- " + "; ".join(problems)))
        records.append({"case": label, "expected": expected, "native": {k: n.get(k) for k in (
            "status", "reason", "graph_sha256", "kernel_graph_sha256", "dispatch_providers")},
            "reference": {k: r.get(k) for k in ("status", "reason", "kernel_graph_sha256", "dispatch_providers")}})
(opts.results / "dispatch-source.json").write_text(json.dumps(records, indent=1, sort_keys=True))
if not opts.correspondence_only:
    print("%d/%d dispatch source cases" % (len(CASES) - failures, len(CASES)))

# ---- correspondence corruptions: the accepted caller graph, mutated in its dispatch and interface rows;
# each refused by both independent correspondence checkers with identical traces (the unmutated graph
# accepted by both, with identical traces).
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from functools import cache  # noqa: E402
from translation import Translation  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402
from function_effects import normalize  # noqa: E402
from dispatch_binding import in_unit_of  # noqa: E402

accepted_path = contracts("the caller over unit A's provider, pinned to A", [pins[A]])
accepted = native("forward", FIX / "forward.c", accepted_path, ["0=%s" % A])
graph = accepted["lowering"]["ir"]
line = next(x for x in graph.splitlines() if x.startswith("  dispatch "))
iface = next(x for x in graph.splitlines() if x.startswith("entry_interface "))
table = next(x for x in graph.splitlines() if x.startswith("interface_table "))
w = line.split()  # dispatch SLOT RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO


def mutate(**k):
    x = list(w)
    for i, v in k.items():
        x[int(i[1:])] = v
    return graph.replace(line, "  " + " ".join(x))


cur, fresh = w[5].split(","), w[6].split(",")
MUTATIONS = [
    ("unmutated", graph, True),
    ("the slot of the other member (destroy's offset)", mutate(i1="8"), False),
    ("another provider id", mutate(i3="1"), False),
    ("arguments reordered", mutate(i4=",".join(reversed(w[4].split(",")))), False),
    ("the byte source's ordinal changed", mutate(i4=w[4].replace("s:1", "s:2")), False),
    ("the result test's operator changed", mutate(i7=w[7].replace("lt:", "le:")), False),
    ("the result test's constant changed", mutate(i7=w[7].split(":")[0] + ":1"), False),
    ("the result test dropped", mutate(i7="none", i10=w[9]), False),
    ("the receiver is the owned child", mutate(i2="3"), False),
    ("current symbols reordered", mutate(i5=",".join([cur[1], cur[0], *cur[2:]])), False),
    ("a fresh symbol reusing a current one", mutate(i6=",".join(fresh[:-1] + [cur[-1]])), False),
    ("the dispatch site moved", mutate(i8="@%d" % (int(w[8][1:]) + 1)), False),
    ("successors swapped", mutate(i9=w[10], i10=w[9]), False),
    ("the interface bindings swapped", graph.replace(iface, "entry_interface " + " ".join(
        "%s:%s" % (a.split(":")[0], b.split(":")[1]) for a, b in zip(iface.split()[1:], reversed(iface.split()[1:])))),
     False),
    ("the interface table's extent changed", graph.replace(table, " ".join(table.split()[:2] + [
        str(int(table.split()[2]) - 8)])), False),
]
rows = [normalize(r) for r in json.loads(accepted_path.read_text())]
rows = in_unit_of(rows, "forward")
source = FIX / "forward.c"


def python_trace(g, function="forward", source=source, rows=rows):
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [opts.system], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(source, opts.audit, [function], function_contracts=json.dumps(rows).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), function, g, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a),
                  offsets=lambda t, paths: tx.member_offsets(source, t, paths), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def native_trace(g, function="forward", source=source, contract_path=accepted_path):
    path = opts.work / ("mutated-" + hashlib.sha256(g.encode()).hexdigest()[:16] + ".ir")
    path.write_text(g)
    run = subprocess.run([opts.crust, "correspond", "--function", function, "--contracts", str(contract_path),
                          "--graph", str(path), *config(), str(source)], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


corruptions = 0
for label, g, ok in MUTATIONS:
    if not ok and g == graph:
        corruptions += 1
        print("FAIL %s: the mutation did not apply" % label)
        continue
    py, na = python_trace(g), native_trace(g)
    same = py == na
    good = same and (py.get("refused") is None) == ok and (ok or py.get("refused"))
    corruptions += not good
    print(("ok   " if good else "FAIL ") + "correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py.get("refused") is None else repr(py.get("refused")), same))
# E2: the caller with declared member writes (member_write.c): its lowered graph accepted by both independent
# checkers with identical traces (the embedded path step, the declared writes, the value formal and the
# footprint checks recorded in the same order by both).
e2_path = contracts("E2 correspondence", [pins[A]], **W)
e2 = native("conn_feed", FIX / "member_write.c", e2_path, ["0=%s" % A])
e2_rows = in_unit_of([normalize(r) for r in json.loads(e2_path.read_text())], "conn_feed")
py = python_trace(e2["lowering"]["ir"], "conn_feed", FIX / "member_write.c", e2_rows) if e2.get("lowering") else {}
na = native_trace(e2["lowering"]["ir"], "conn_feed", FIX / "member_write.c", e2_path) if e2.get("lowering") else {}
good = bool(py) and py == na and py.get("refused") is None
corruptions += not good
print(("ok   " if good else "FAIL ") + "correspondence, E2 member writes: %s (traces identical: %s)" % (
    "accepted" if py.get("refused") is None else repr(py.get("refused")), py == na))
# S2: the caller with an unmodelled condition (cond_forward.c): accepted by both checkers with identical traces
# (the declared reads, the import, the choice and its paired two-target edges recorded in the same order).
s2_path = contracts("S2 correspondence", [pins[A]], **S)
s2 = native("conn_cond", FIX / "cond_forward.c", s2_path, ["0=%s" % A])
s2_rows = in_unit_of([normalize(r) for r in json.loads(s2_path.read_text())], "conn_cond")
s2_graph = (s2.get("lowering") or {}).get("ir", "")
EXTRA = [("S2 unmodelled condition", s2_graph, True)]
# its corruption: the choice's successors collapsed to one (the owed alternative dropped)
choice = next((l for l in s2_graph.splitlines() if len(l.split()) == 3 and l.split()[0] == "edges"), None)
if not choice:
    corruptions += 1
    print("FAIL correspondence, S2: the accepted graph has no two-target choice")
else:
    EXTRA.append(("S2 the choice's owed alternative dropped", s2_graph.replace(choice, "  edges " + choice.split()[2]),
                  False))
for label, g, ok in EXTRA:
    py = python_trace(g, "conn_cond", FIX / "cond_forward.c", s2_rows) if g else {}
    na = native_trace(g, "conn_cond", FIX / "cond_forward.c", s2_path) if g else {}
    good = bool(py) and py == na and (py.get("refused") is None) == ok and (ok or py.get("refused"))
    corruptions += not good
    print(("ok   " if good else "FAIL ") + "correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py.get("refused") is None else repr(py.get("refused")), py == na))
total = len(MUTATIONS) + 1 + len(EXTRA) + (0 if choice else 1)
print("%d/%d dispatch correspondence controls" % (total - corruptions, total))
sys.exit(1 if failures or corruptions else 0)
