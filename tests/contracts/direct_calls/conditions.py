#!/usr/bin/env python3
"""S1-C: conditional source correspondence and branch specialization under explicit entry premises, both routes.

The caller `xreq_complete` (fixtures/cond_complete.c) has the shape of Keel's `kl_http_request_body_complete`:
it reads its connection through the bound accessor `xreq_conn` (S1-B), tests it, and either feeds the request's own
reader through the receiver's interface (no connection) or applies the verified callee `mark_owed`'s summary to the
connection (M1). Each entry alternative is a separate single-entry contract with an entry `condition`:
- A: `r->ctx` null (a trusted premise, its own row Q1); the access path is `r->reader`, receiver nullable;
- B: `r->ctx` non-null: the path's first step, already premised by P1 (no new premise); then `req.reader`.

Under a condition the source's test of the condition value is decided. The lowering and both correspondence checkers
each derive the selected branch from the contract and the source and analyse only the specialized body; the
excluded branch is never analysed. Nothing is claimed for executions where an alternative's condition fails, and no
alternative is a verification of the whole function: combining them is increment D.

Accepted alternatives must agree across the routes on the caller graph, the kernel graph, the binding and the
premises. Controls: reversed polarity (in the source and in the contract), the wrong member or accessor, a
reassignment or a call between the read and the test, a dereference or another use of a null condition value,
graphs with the excluded branch's effects or without the selected branch's, and a coordinated source and graph
corruption; both checkers must refuse with identical traces.

Synthetic; not production evidence.
"""
import argparse
import hashlib
import json
import subprocess
import sys
from functools import cache
from pathlib import Path

parser = argparse.ArgumentParser()
for flag in ("crust", "driver", "lean", "system", "clang", "audit"):
    parser.add_argument("--" + flag, required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
opts = parser.parse_args()

here = Path(__file__).resolve().parent
root = here.parents[2]
T = root / "tests/contracts"
DS = T / "dispatch_source"
FIX = DS / "fixtures"
INCLUDES = [T / "entry_scalars/include", T / "consumed_records/include", T / "typed_instances/include",
            T / "receiver_resize/include", DS / "include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402
from function_effects import normalize  # noqa: E402
from dispatch_binding import in_unit_of  # noqa: E402

opts.work.mkdir(parents=True, exist_ok=True)
opts.results.mkdir(parents=True, exist_ok=True)

pool = json.loads((T / "typed_instances/interfaces.json").read_text())["pool"]
R = json.loads((T / "receiver_resize/interfaces.json").read_text())["pool_realloc"]
R5 = dict(R, parameter=dict(R["parameter"], preserves="prefix"))
REL = [{"le": ["len", "cap"]}, {"le": ["len", "max_size"], "if_positive": "max_size"}]
SOURCE = {"parameter": 1, "kind": "byte_source", "region": {"length": 2}, "disjoint": True, "unshared": True}
INPUTS = [SOURCE, {"parameter": 2, "kind": "size"}]
SLOTS = {"feed": 0, "destroy": 1}
ZERO = "0" * 64
WRITE = {"level": 0, "member": "cut", "access": "write"}
MAIN, VARIANTS, READER = FIX / "cond_complete.c", FIX / "cond_variants.c", FIX / "a/reader.c"
STEP_CTX = {"member": "ctx", "designates": "SConn", "accessor": "xreq_conn"}
PATH_A = {"steps": [{"member": "reader"}], "nullable": True}
PATH_B = {"steps": [STEP_CTX, {"member": "reader", "within": ["req"]}], "nullable": False}  # as mark_owed's
COND = {"member": "ctx", "designates": "SConn", "accessor": "xreq_conn"}


def row(name, linkage, mode, iface, path=None, inputs=None, **extra):
    r = {"function": name, "linkage": linkage, "evidence": "definition",
         "permissions": [{"parameter": 0, "permission": mode}], "effects": [], "result": {"scalar": True},
         "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                       nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                       exit_relations=REL, initialized="len", interface=iface)}
    if path is not None:
        r["entry"]["path"] = path
    if inputs:
        r["inputs"] = inputs
    r["entry"].update(extra)
    return r


FEED = row("feed_impl", "internal", "exclusive", {"slots": SLOTS}, inputs=INPUTS)
CALLEE = row("mark_owed", "internal", "shared", {"slots": SLOTS, "factory": "reader_create"},
             {"steps": [{"member": "reader", "within": ["req"]}], "nullable": False}, accesses=[WRITE],
             imports=[{"function": "sconn_resumed", "argument": 0}])


def alternative(which, function, feed_pin, call_pin, null=None, path=None, condition=None):
    """Alternative A or B of `function` as one single-entry contract (with its condition)."""
    if which == "A":
        iface = {"slots": SLOTS, "providers": [feed_pin], "factory": "reader_create"}
        r = row(function, "external", "exclusive", iface, path or PATH_A, INPUTS)
    else:
        iface = {"slots": SLOTS, "factory": "reader_create"}
        r = row(function, "external", "exclusive", iface, path or PATH_B, INPUTS,
                accesses=[{"level": 1, "member": "cut", "access": "write"}],
                calls=[dict(call_pin, id=5, argument=1)])
    r["entry"]["condition"] = condition or dict(COND, null=(which == "A") if null is None else null)
    return r


def write(rows, tag):
    p = opts.work / ("%s-%s.json" % (tag, hashlib.sha256(json.dumps(rows).encode()).hexdigest()[:16]))
    p.write_text(json.dumps(rows))
    return p


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", opts.system]


def native(function, source, path, providers=()):
    run = subprocess.run([opts.crust, "verify", "--function", function, "--contracts", str(path), *config(),
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def reference(function, source, path, providers=()):
    run = subprocess.run([opts.driver, "--source", str(source), "--admit-function", function, "--contracts", str(path),
                          "--lean", opts.lean, *config(), *sum((["--provider", p] for p in providers), [])],
                         capture_output=True, text=True, timeout=7200)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


failures, counted = [], [0]


def check_(label, ok, detail=""):
    counted[0] += 1
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail and not ok else ""))
    if not ok:
        failures.append(label)


def strip(ps):
    return [{k: v for k, v in p.items() if k != "status"} for p in ps or []]


def pin(function, receipt, linkage="internal"):
    return dict(function=function, linkage=linkage, source_sha256=receipt.get("source_sha256") or ZERO,
                graph_sha256=receipt.get("graph_sha256") or ZERO,
                contract_sha256=receipt.get("effective_contracts_sha256") or ZERO)


ZPIN_FEED = dict(id=0, **pin("feed_impl", {}))
ZPIN_CALL = pin("mark_owed", {})
# The dispatch provider's qualified evidence (its own unit) and the callee's (verified in each caller unit).
feed_r = native("feed_impl", READER, write(pool + [R5, FEED, alternative("A", "xreq_complete", ZPIN_FEED, ZPIN_CALL)],
                                           "pin"))
FEED_PIN = dict(id=0, **pin("feed_impl", feed_r))
check_("the dispatch provider feed_impl is verified in its own unit", feed_r.get("status") == "native_verified",
       str(feed_r.get("reason")))
CALL_PINS = {}
for unit in (MAIN, VARIANTS):
    own = native("mark_owed", unit, write(pool + [R5, CALLEE, alternative("B", "xreq_complete", FEED_PIN, ZPIN_CALL)],
                                          "callee"))
    CALL_PINS[unit] = pin("mark_owed", own)
    check_("the callee mark_owed is verified in %s" % unit.name, own.get("status") == "native_verified",
           str(own.get("reason")))


def rows_for(which, function, unit, **kw):
    # each alternative's contract holds only what it binds: A the dispatch provider, B the direct callee
    return pool + [R5, FEED if which == "A" else CALLEE, alternative(which, function, FEED_PIN, CALL_PINS[unit], **kw)]


def providers(which, unit):
    return ["0=%s" % READER] if which == "A" else ["5=%s" % unit]


def both(which, function, unit, **kw):
    p_ = write(rows_for(which, function, unit, **kw), "c")
    return native(function, unit, p_, providers(which, unit)), reference(function, unit, p_, providers(which, unit)), p_


# ---- the two alternatives, each verified as its own conditional entry record
accepted = {}
for which in ("A", "B"):
    n_, r_, p_ = both(which, "xreq_complete", MAIN)
    accepted[which] = (n_, r_, p_)
    check_("alternative %s of xreq_complete: native_verified and verified_with_trust" % which,
           n_.get("status") == "native_verified" and r_.get("status") == "verified_with_trust" and
           (r_.get("witness") or {}).get("verdict") == "accepted", "%s | %s" % (n_.get("reason"), r_.get("reason")))
    check_("alternative %s: both routes, the same graph, kernel graph, binding and premises" % which,
           n_.get("graph_sha256") == (r_.get("source_correspondence") or {}).get("graph_sha256") and
           n_.get("kernel_graph_sha256") == r_.get("kernel_graph_sha256") and
           strip(n_.get("dispatch_providers")) == strip(r_.get("dispatch_providers")) and
           n_.get("trusted_premises") == r_.get("requires"))
na, nb = accepted["A"][0], accepted["B"][0]
qa = [p for p in na.get("trusted_premises") or [] if ".crust.entry.Q1 " in p or "=crust.entry.Q1 " in p]
qb = [p for p in nb.get("trusted_premises") or [] if "crust.entry.Q1" in p]
check_("A's null condition is its own trusted premise Q1 (receipt provenance); B adds none (P1 premises it)",
       len(qa) == 1 and "is null at entry" in qa[0] and not qb, json.dumps(qa)[:300])
ga, gb = (na.get("lowering") or {}).get("ir", ""), (nb.get("lowering") or {}).get("ir", "")
check_("non-vacuity: A's graph holds the selected branch's dispatch and no call; B's the call and no dispatch",
       " dispatch " in ga and " call " not in ga and " call " in gb and " dispatch " not in gb,
       "A ops %s | B ops %s" % (sorted({w.split()[0] for w in ga.splitlines() if w.strip()}),
                                sorted({w.split()[0] for w in gb.splitlines() if w.strip()})))

# ---- correspondence: both checkers, independently, on the same source, contract and graph; identical traces
def trace_pair(graph_, source, function, contract_path):
    rows_ = in_unit_of([normalize(x) for x in json.loads(contract_path.read_text())], function)
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [opts.system], scoped_admission=True)
    py = {}
    try:
        ast, _ = tx.parse(source, opts.audit, [function], function_contracts=None,
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), function, graph_, rows_, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda rr, nn, d, o, a=None: container_layout(tx, source, rr, nn, d, o, a),
                  offsets=lambda t, paths: tx.member_offsets(source, t, paths), trace=py)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    gp = opts.work / ("cgraph-" + hashlib.sha256(graph_.encode()).hexdigest()[:16] + ".ir")
    gp.write_text(graph_)
    run_ = subprocess.run([opts.crust, "correspond", "--function", function, "--contracts", str(contract_path),
                           "--graph", str(gp), *config(), str(source)], capture_output=True, text=True, timeout=900)
    try:
        na_ = json.loads(run_.stdout).get("trace", {})
    except ValueError:
        na_ = {"error": run_.stderr[-300:]}
    return json.loads(json.dumps(py)), na_


def op_line(graph_, op):
    return next((ln for ln in graph_.splitlines() if ln.split()[:1] == [op]), None)


pa, pb = accepted["A"][2], accepted["B"][2]
NOT_READ = "the condition value is not the condition accessor's read of formal 0, declared first"
NOT_TESTED = "the condition value is not tested by the next statement"
USED = "the condition value is used other than by its test"
NOT_LOAD = "is not exactly the load of"
# ---- refusals: both routes (whose lowering refuses first), then each checker independently on the same source and
# contract with the alternative's accepted graph; every refusal for the intended reason
CONTROLS = [
    # (label, alternative, function, unit, contract overrides, the intended reason: one for both layers, or the
    # lowering's (in both routes) and the checkers')
    ("A over a source whose test's polarity is reversed", "A", "xreq_reversed", VARIANTS, {}, USED),
    ("B over a source whose test's polarity is reversed (the other branch selected and analysed)", "B",
     "xreq_reversed", VARIANTS, {}, (None, "access path used other than by its admitted reads")),
    ("A's path with a non-null condition (reversed in the contract)", "A", "xreq_complete", MAIN, {"null": False},
     "a non-null condition is not the path's first step"),
    ("B's path with a null condition (reversed in the contract: contradicts P1)", "B", "xreq_complete", MAIN,
     {"null": True}, "a null condition contradicts the path's first-step premise"),
    ("A with the condition on another void * member", "A", "xreq_complete", MAIN,
     {"condition": dict(COND, member="other", null=True)}, NOT_LOAD),
    ("A with the condition on a typed pointer member", "A", "xreq_complete", MAIN,
     {"condition": dict(COND, member="reader", null=True)}, "the condition member differs from its declaration"),
    ("A with another accessor than the source's", "A", "xreq_complete", MAIN,
     {"condition": dict(COND, accessor="xreq_conn_other", null=True)}, (NOT_LOAD, NOT_READ)),
    ("A with an accessor whose body differs (an extra statement), the source's own", "A", "xreq_extra_acc", VARIANTS,
     {"condition": dict(COND, accessor="xreq_conn_extra", null=True)}, NOT_LOAD),
    ("A with the condition designating another record (through its own accessor)", "A", "xreq_complete", MAIN,
     {"condition": dict(COND, designates="NConn", accessor="xreq_conn_nconn", null=True)}, NOT_READ),
    ("A over a source reading through another accessor", "A", "xreq_other_acc", VARIANTS, {}, NOT_READ),
    ("A over a source reassigning the value before its test", "A", "xreq_reassigned", VARIANTS, {}, NOT_TESTED),
    ("B over a source reassigning the value before its test", "B", "xreq_reassigned", VARIANTS, {}, NOT_TESTED),
    ("A over a source calling between the read and the test", "A", "xreq_intervening", VARIANTS, {}, NOT_TESTED),
    ("B over a source calling between the read and the test", "B", "xreq_intervening", VARIANTS, {}, NOT_TESTED),
    ("A over a source dereferencing the null condition value", "A", "xreq_deref", VARIANTS, {}, USED),
    ("A over a source using the null condition value beyond its test", "A", "xreq_extra_use", VARIANTS, {}, USED),
    ("B with a non-null condition whose path step has no accessor", "B", "xreq_complete", MAIN,
     {"path": {"steps": [{"member": "ctx", "designates": "SConn"}, {"member": "reader", "within": ["req"]}],
               "nullable": False}}, "a non-null condition is not the path's first step"),
]
for label, which, function, unit, kw, reasons in CONTROLS:
    reason, checker_reason = reasons if isinstance(reasons, tuple) else (reasons, reasons)
    n_, r_, cp_ = both(which, function, unit, **kw)
    check_("%s: unsupported by both routes%s" % (label, " (%s)" % reason if reason else ""),
           n_.get("status") == "unsupported" and r_.get("status") == "unsupported" and
           (reason is None or (reason in (n_.get("reason") or "") and reason in (r_.get("reason") or ""))),
           "native %s %r; reference %s %r" % (n_.get("status"), (n_.get("reason") or "")[:200], r_.get("status"),
                                              (r_.get("reason") or "")[:200]))
    py_, na_ = trace_pair(ga if which == "A" else gb, unit, function, cp_)
    check_("%s: each checker refuses (%r; traces identical: %s)" % (label, py_.get("refused"), py_ == na_),
           bool(py_.get("needs")) and py_ == na_ and py_.get("refused") is not None and
           (checker_reason is None or checker_reason in py_["refused"]))

da, cb = op_line(ga, "dispatch"), op_line(gb, "call")
p_rev_a = write(rows_for("A", "xreq_reversed", VARIANTS), "c")
CORR = [
    # (label, graph, source, function, contract, accepted)
    ("A's graph against A", ga, MAIN, "xreq_complete", pa, True),
    ("B's graph against B", gb, MAIN, "xreq_complete", pb, True),
    ("A's contract with B's graph (the excluded branch's effects)", gb, MAIN, "xreq_complete", pa, False),
    ("B's contract with A's graph (the excluded branch's effects)", ga, MAIN, "xreq_complete", pb, False),
    ("A's graph without the selected branch's dispatch", ga.replace(da, "  edges " + da.split()[-1]) if da else "",
     MAIN, "xreq_complete", pa, False),
    ("B's graph without the selected branch's call", gb.replace(cb, "  edges " + cb.split()[-1]) if cb else "",
     MAIN, "xreq_complete", pb, False),
    ("coordinated: a reversed-polarity source with the graph of its then-branch", ga, VARIANTS, "xreq_reversed",
     p_rev_a, False),
]
for label, g_, source, function, cpath, ok_ in CORR:
    py_, na_ = trace_pair(g_, source, function, cpath)
    check_("correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py_.get("refused") is None else repr(py_.get("refused")), py_ == na_),
        bool(py_.get("needs")) and py_ == na_ and (py_.get("refused") is None) == ok_)

total = counted[0]
(opts.results / "conditions.json").write_text(json.dumps(
    {"checks": total, "failures": failures, "graphs": {"A": ga, "B": gb},
     "premises": {"A": na.get("trusted_premises"), "B": nb.get("trusted_premises")}}, indent=1))
print("%d/%d entry-condition checks" % (total - len(failures), total))
sys.exit(1 if failures else 0)
