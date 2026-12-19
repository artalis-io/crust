#!/usr/bin/env python3
"""M1 (increment 3): direct calls of qualified leaf callees from source, by both routes.

A caller (`conn_mark`) directly calls a verified leaf callee (`mark_owed`: no dispatch or call of its own; an E2
write and an imported read-only call over the access path `c->req.reader`). The callee is verified as its own
function in its own unit and pinned by the caller's contract (`calls`: function, linkage, unit, verified graph and
effective contract digests, the access-path level of the call's first argument). Each route:
- verifies the callee;
- binds it: the L3c checks, with the call's callee type in place of a slot's, plus the composition checks (the same
  record, the caller's path from the call's level, every callee write declared by the caller);
- accounts for every premise of the callee's receipt, each discharged (with its reason) or propagated (W and C rows,
  with provenance, into the caller's premises);
- embeds the callee's graph as a direct target (`provider ID direct`), applied by `call` through the same summary
  application as a dispatch.

Accepted callers must agree across the routes on the caller graph, the kernel graph, the binding, the premise
accounting and the premises; refusals on the status. The correspondence controls mutate the accepted graph's call
term; both checkers must refuse with identical traces.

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
parser.add_argument("--crust", required=True)
parser.add_argument("--driver", required=True)
parser.add_argument("--lean", required=True)
parser.add_argument("--system", required=True)
parser.add_argument("--clang", required=True)
parser.add_argument("--audit", required=True)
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
SLOTS = {"feed": 0, "destroy": 1}
ZERO = "0" * 64
WRITE = {"level": 0, "member": "cut", "access": "write"}


def row(name, linkage, mode, path, **extra):
    r = {"function": name, "linkage": linkage, "evidence": "definition",
         "permissions": [{"parameter": 0, "permission": mode}], "effects": [], "result": {"scalar": True},
         "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                       nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                       exit_relations=REL, initialized="len",
                       interface={"slots": SLOTS, "factory": "reader_create"},
                       path={"steps": [{"member": "reader", "within": ["req"]}], "nullable": path})}
    r["entry"].update(extra)
    return r


def callee(mode="shared"):
    return row("mark_owed", "internal", mode, False, accesses=[WRITE],
               imports=[{"function": "sconn_resumed", "argument": 0}])


def caller(pin, accesses=(WRITE,), level=0, mode="exclusive"):
    return row("conn_mark", "external", mode, True, accesses=list(accesses),
               calls=[dict(pin, id=5, argument=level)])


def contracts(label, pin, callee_mode="shared", **kw):
    rows = pool + [R5, callee(callee_mode), caller(pin, **kw)]
    path = opts.work / ("contracts-" + hashlib.sha256(label.encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path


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


failures = []
counted = [0]


def check_(label, ok, detail=""):
    counted[0] += 1
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail and not ok else ""))
    if not ok:
        failures.append(label)


LEAF = FIX / "call_leaf.c"
ZPIN = dict(function="mark_owed", linkage="internal", source_sha256=ZERO, graph_sha256=ZERO, contract_sha256=ZERO)
# The callee's qualified evidence: its own receipt in its own unit (the caller's row is outside that unit's scope).
own = native("mark_owed", LEAF, contracts("callee", ZPIN))
own_r = reference("mark_owed", LEAF, contracts("callee", ZPIN))
check_("the leaf callee mark_owed is verified in its own unit by both routes",
       own.get("status") == "native_verified" and own_r.get("status") == "verified_with_trust",
       "%s %s" % (own.get("reason"), own_r.get("reason")))
pin = dict(ZPIN, source_sha256=own.get("source_sha256") or ZERO, graph_sha256=own.get("graph_sha256") or ZERO,
           contract_sha256=own.get("effective_contracts_sha256") or ZERO)
supplied = ["5=%s" % LEAF]
accepted_path = contracts("accepted", pin)
n, r = native("conn_mark", LEAF, accepted_path, supplied), reference("conn_mark", LEAF, accepted_path, supplied)
check_("conn_mark's direct call: native_verified and verified_with_trust (Lean accepted)",
       n.get("status") == "native_verified" and r.get("status") == "verified_with_trust" and
       (r.get("witness") or {}).get("verdict") == "accepted", "%s %s" % (n.get("reason"), r.get("reason")))
check_("both routes: the same caller graph and kernel graph (the callee embedded as a direct target)",
       n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
       n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and "provider 5 direct" in (
           n.get("kernel_ir") or "provider 5 direct") and
       any(l.startswith("  call ") for l in ((n.get("lowering") or {}).get("ir") or "").splitlines()))
strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
check_("both routes: the same binding (nine checks and three composition checks) and premise accounting",
       strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
       len((n.get("dispatch_providers") or [{}])[0].get("binding", [])) == 12)
check_("both routes: the same premises, in order", n.get("trusted_premises") == r.get("requires"))
record = (n.get("dispatch_providers") or [{}])[0].get("premises") or []
callee_rows = own.get("trusted_premises") or []
check_("every premise of the callee's receipt is accounted for, once",
       [x["premise"] for x in record] == callee_rows and
       all(x["disposition"] in ("discharged", "propagated") for x in record))
inherited = [p for p in n.get("trusted_premises", []) if "[inherited via the direct call of mark_owed" in p]
check_("the callee's W0 and C0 rows are propagated into the caller's premises, with provenance",
       len(inherited) == 2 and any(".W0 member write" in p for p in inherited) and
       any(".C0 imported call: sconn_resumed" in p for p in inherited))
check_("no propagated row is rendered as established (each keeps its trusted wording)",
       all("not established here" in p or "not verified" in p for p in inherited))

CONTROLS = [
    ("a pin for another function", dict(pin=dict(pin, function="conn_mark")), LEAF, "unsupported"),
    ("a unit substitution", dict(pin=dict(pin, source_sha256=hashlib.sha256(b"u").hexdigest())), LEAF, "unsupported"),
    ("a graph substitution", dict(pin=dict(pin, graph_sha256=hashlib.sha256(b"g").hexdigest())), LEAF, "unsupported"),
    ("a contract substitution", dict(pin=dict(pin, contract_sha256=hashlib.sha256(b"c").hexdigest())), LEAF,
     "unsupported"),
    ("the callee's write not declared by the caller", dict(pin=pin, accesses=()), LEAF, "unsupported"),
    ("the call's argument at another level (the receiver's)", dict(pin=pin, level=1), LEAF, "unsupported"),
    ("an exclusive callee under a shared caller", dict(pin=pin, mode="shared", callee_mode="exclusive"), LEAF,
     "unsupported-or-rejected"),
    ("the call without the caller's null test (the callee's root premised non-null)", dict(pin=pin),
     FIX / "call_untested.c", "rejected"),
    ("the callee through a function-pointer variable", dict(pin=pin), FIX / "call_fnptr.c", "unsupported"),
]
records = []
for label, kw, source, expected in CONTROLS:
    kw = dict(kw)
    p = contracts(label, kw.pop("pin"), **kw)
    cn, cr = native("conn_mark", source, p, supplied), reference("conn_mark", source, p, supplied)
    want = ("unsupported", "rejected") if expected == "unsupported-or-rejected" else (expected,)
    ok = cn.get("status") in want and cr.get("status") == cn.get("status")
    check_("control, %s: %s" % (label, expected), ok, "native %s %r; reference %s %r" % (
        cn.get("status"), (cn.get("reason") or "")[:120], cr.get("status"), (cr.get("reason") or "")[:120]))
    records.append({"control": label, "native": cn.get("status"), "reference": cr.get("status"),
                    "reason": cn.get("reason")})

# ---- correspondence: the accepted caller graph, its call term mutated; both checkers refuse, identical traces.
graph = (n.get("lowering") or {}).get("ir", "")
rows = in_unit_of([normalize(x) for x in json.loads(accepted_path.read_text())], "conn_mark")


def python_trace(g):
    tx = Translation(opts.clang, [LEAF], [str(i) for i in INCLUDES], [], [opts.system], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(LEAF, opts.audit, ["conn_mark"], function_contracts=json.dumps(rows).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, LEAF, LEAF.read_bytes(), "conn_mark", g, rows, tx.files[str(LEAF)],
                  sizes=lambda t: tx.type_sizes(LEAF, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, LEAF, ast, tag, d)),
                  containers=lambda rr, nn, d, o, a=None: container_layout(tx, LEAF, rr, nn, d, o, a),
                  offsets=lambda t, paths: tx.member_offsets(LEAF, t, paths), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def native_trace(g):
    path = opts.work / ("graph-" + hashlib.sha256(g.encode()).hexdigest()[:16] + ".ir")
    path.write_text(g)
    run = subprocess.run([opts.crust, "correspond", "--function", "conn_mark", "--contracts", str(accepted_path),
                          "--graph", str(path), *config(), str(LEAF)], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


line = next((l for l in graph.splitlines() if l.startswith("  call ")), "")
w = line.split()
MUTATIONS = [("unmutated", graph, True)]
if w:
    def mutate(**at):
        x = list(w)
        for i, v in at.items():
            x[int(i[1:])] = v
        return graph.replace(line, "  " + " ".join(x))
    cur, fr = w[4].split(","), w[5].split(",")
    MUTATIONS += [
        ("another target id", mutate(i2="6"), False),
        ("the result test's constant changed", mutate(i6=w[6].split(":")[0] + ":0"), False),
        ("the result test dropped", mutate(i6="none", i9=w[8]), False),
        ("the call site moved", mutate(i7="@%d" % (int(w[7][1:]) + 1)), False),
        ("successors swapped", mutate(i8=w[9], i9=w[8]), False),
        ("current symbols reordered", mutate(i4=",".join([cur[1], cur[0], *cur[2:]])), False),
        ("a fresh symbol reusing a current one", mutate(i5=",".join(fr[:-1] + [cur[-1]])), False),
        ("the call turned into a dispatch", graph.replace(line, "  dispatch 8 " + " ".join(w[1:])), False),
    ]
for label, g, ok in MUTATIONS:
    if not ok and g == graph:
        check_("correspondence, %s: the mutation applied" % label, False)
        continue
    py, na = python_trace(g), native_trace(g)
    good = bool(py.get("needs")) and py == na and (py.get("refused") is None) == ok
    check_("correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py.get("refused") is None else repr(py.get("refused")), py == na), good)

# ---- S1-A: the callee's argument is a path value reached through a designated `void *` member, converted to its designation
# (path level 1), and its result is discarded with `(void)` (fixtures/call_cast.c: xreq_mark).
CAST = FIX / "call_cast.c"
CASTPATH = {"steps": [{"member": "ctx", "designates": "SConn"}, {"member": "reader", "within": ["req"]}],
            "nullable": False}


def cast_rows(pin_, designates="SConn", level=1, accesses=({"level": 1, "member": "cut", "access": "write"},),
              calls=True):
    caller_ = row("xreq_mark", "external", "exclusive", False,
                  accesses=list(accesses), **({"calls": [dict(pin_, id=5, argument=level)]} if calls else {}))
    caller_["entry"]["path"] = json.loads(json.dumps(CASTPATH).replace('"SConn"', json.dumps(designates)))
    caller_["result"] = {"void": True}
    rows_ = pool + [R5, callee(), caller_]
    path_ = opts.work / ("cast-" + hashlib.sha256(json.dumps(rows_).encode()).hexdigest()[:16] + ".json")
    path_.write_text(json.dumps(rows_))
    return path_


cown = native("mark_owed", CAST, cast_rows(ZPIN))
cpin = dict(ZPIN, source_sha256=cown.get("source_sha256") or ZERO, graph_sha256=cown.get("graph_sha256") or ZERO,
            contract_sha256=cown.get("effective_contracts_sha256") or ZERO)
cpath = cast_rows(cpin)
cn, cr = native("xreq_mark", CAST, cpath, ["5=%s" % CAST]), reference("xreq_mark", CAST, cpath, ["5=%s" % CAST])
check_("S1-A: the call's argument a designated path value (level 1), its result discarded: native_verified and "
       "verified_with_trust", cn.get("status") == "native_verified" and cr.get("status") == "verified_with_trust" and
       (cr.get("witness") or {}).get("verdict") == "accepted", "%s %s" % (cn.get("reason"), cr.get("reason")))
check_("S1-A: both routes, the same graph, kernel graph, binding and premises",
       cn.get("graph_sha256") == (cr.get("source_correspondence") or {}).get("graph_sha256") and
       cn.get("kernel_graph_sha256") == cr.get("kernel_graph_sha256") and
       strip(cn.get("dispatch_providers")) == strip(cr.get("dispatch_providers")) and
       cn.get("trusted_premises") == cr.get("requires"))
cline = next((l for l in ((cn.get("lowering") or {}).get("ir") or "").splitlines() if l.startswith("  call ")), "")
check_("S1-A: the discarded result keeps every outcome class: the call has no result test and the callee's W and C "
       "rows are inherited at level 1", cline.split()[6:7] == ["none"] and
       any("instantiated key W1]" in p_ for p_ in cn.get("trusted_premises") or []) and
       any("instantiated key C1]" in p_ for p_ in cn.get("trusted_premises") or []))
for label, path_, want in (
        ("S1-A control: the path designating another type (NConn)", cast_rows(cpin, designates="NConn"),
         "unsupported"),
        ("S1-A control: the call's argument declared at the root level", cast_rows(cpin, level=0), "unsupported"),
        ("S1-A control: the callee not pinned (no calls)", cast_rows(cpin, calls=False), "unsupported"),
        ("S1-A control: the callee's write undeclared at the composed level", cast_rows(cpin, accesses=()),
         "unsupported")):
    xn, xr = native("xreq_mark", CAST, path_, ["5=%s" % CAST] if "not pinned" not in label else []), \
        reference("xreq_mark", CAST, path_, ["5=%s" % CAST] if "not pinned" not in label else [])
    check_("%s: %s" % (label, want), xn.get("status") == want and xr.get("status") == want,
           "native %s %r; reference %s %r" % (xn.get("status"), (xn.get("reason") or "")[:120], xr.get("status"),
                                              (xr.get("reason") or "")[:120]))
crows = in_unit_of([normalize(x) for x in json.loads(cpath.read_text())], "xreq_mark")


def trace_pair(graph_, source, function, rows_, contract_path):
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


cgraph = (cn.get("lowering") or {}).get("ir", "")
cw = cline.split()
CMUT = [("unmutated", cgraph, True)]
if cw:
    CMUT += [("a result test added to the discarded call",
              cgraph.replace(cline, "  " + " ".join(cw[:6] + ["eq:1"] + cw[7:])), False),
             ("the call removed (its block an edge)", cgraph.replace(cline, "  edges " + cw[8]), False),
             ("another target id", cgraph.replace(cline, "  " + " ".join(cw[:2] + ["6"] + cw[3:])), False)]
for label, g_, ok_ in CMUT:
    py_, na_ = trace_pair(g_, CAST, "xreq_mark", crows, cpath)
    check_("S1-A correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py_.get("refused") is None else repr(py_.get("refused")), py_ == na_),
        bool(py_.get("needs")) and py_ == na_ and (py_.get("refused") is None) == ok_)

# ---- S1-B: the connection read through a bound accessor (fixtures/call_accessor.c: xreq_mark_acc, accessor
# xreq_conn, `return (SConn *)r->ctx;`), whose body both checkers bind from the source.
ACC = FIX / "call_accessor.c"


def acc_rows(pin_, accessor="xreq_conn", step_extra=None, path_=None):
    caller_ = row("xreq_mark_acc", "external", "exclusive", False,
                  accesses=[{"level": 1, "member": "cut", "access": "write"}],
                  calls=[dict(pin_, id=5, argument=1)])
    first = {"member": "ctx", "designates": "SConn", **({"accessor": accessor} if accessor else {})}
    caller_["entry"]["path"] = path_ or {"steps": [first, {"member": "reader", "within": ["req"]}], "nullable": False}
    if step_extra:
        caller_["entry"]["path"]["steps"][1].update(step_extra)
    caller_["result"] = {"void": True}
    rows_ = pool + [R5, callee(), caller_]
    p_ = opts.work / ("acc-" + hashlib.sha256(json.dumps(rows_).encode()).hexdigest()[:16] + ".json")
    p_.write_text(json.dumps(rows_))
    return p_


aown = native("mark_owed", ACC, acc_rows(ZPIN))
apin = dict(ZPIN, source_sha256=aown.get("source_sha256") or ZERO, graph_sha256=aown.get("graph_sha256") or ZERO,
            contract_sha256=aown.get("effective_contracts_sha256") or ZERO)
apath = acc_rows(apin)
an_, ar_ = native("xreq_mark_acc", ACC, apath, ["5=%s" % ACC]), reference("xreq_mark_acc", ACC, apath, ["5=%s" % ACC])
check_("S1-B: the path read through the bound accessor xreq_conn: native_verified and verified_with_trust",
       an_.get("status") == "native_verified" and ar_.get("status") == "verified_with_trust" and
       (ar_.get("witness") or {}).get("verdict") == "accepted", "%s %s" % (an_.get("reason"), ar_.get("reason")))
check_("S1-B: both routes, the same graph, kernel graph, binding and premises; the accessor named as a checked "
       "expansion in P1, the designation still the premise",
       an_.get("graph_sha256") == (ar_.get("source_correspondence") or {}).get("graph_sha256") and
       an_.get("kernel_graph_sha256") == ar_.get("kernel_graph_sha256") and
       strip(an_.get("dispatch_providers")) == strip(ar_.get("dispatch_providers")) and
       an_.get("trusted_premises") == ar_.get("requires") and
       any("(read through xreq_conn, whose body both checkers establish" in p_ for p_ in
           an_.get("trusted_premises") or []))
for label, path_, source, want in (
        ("S1-B control: the bound accessor with an extra statement", acc_rows(apin, "xreq_conn_extra"), ACC,
         "unsupported"),
        ("S1-B control: the bound accessor reading another member", acc_rows(apin, "xreq_conn_other"), ACC,
         "unsupported"),
        ("S1-B control: the bound accessor casting to another type", acc_rows(apin, "xreq_conn_nconn"), ACC,
         "unsupported"),
        ("S1-B control: an accessor that is not defined", acc_rows(apin, "xreq_conn_absent"), ACC, "unsupported"),
        ("S1-B control: an accessor on a step without a designation", acc_rows(apin, step_extra={"accessor":
                                                                                                 "xreq_conn"}),
         ACC, "unsupported"),
        ("S1-B control: the source reads through another accessor than the bound one", apath,
         FIX / "call_accessor_other.c", "unsupported")):
    xn, xr = native("xreq_mark_acc", source, path_, ["5=%s" % source]), \
        reference("xreq_mark_acc", source, path_, ["5=%s" % source])
    check_("%s: %s" % (label, want), xn.get("status") == want and xr.get("status") == want,
           "native %s %r; reference %s %r" % (xn.get("status"), (xn.get("reason") or "")[:140], xr.get("status"),
                                              (xr.get("reason") or "")[:140]))
arows = in_unit_of([normalize(x) for x in json.loads(apath.read_text())], "xreq_mark_acc")
agraph = (an_.get("lowering") or {}).get("ir", "")
for label, source, ok_ in (("the accessor caller against its own graph", ACC, True),
                           ("a source reading through another accessor, against that graph",
                            FIX / "call_accessor_other.c", False)):
    py_, na_ = trace_pair(agraph, source, "xreq_mark_acc", arows, apath)
    check_("S1-B correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py_.get("refused") is None else repr(py_.get("refused")), py_ == na_),
        bool(py_.get("needs")) and py_ == na_ and (py_.get("refused") is None) == ok_)

(opts.results / "direct-calls.json").write_text(json.dumps(
    {"accepted": {k: n.get(k) for k in ("status", "graph_sha256", "kernel_graph_sha256", "dispatch_providers",
                                         "trusted_premises")},
     "controls": records}, indent=1, sort_keys=True))
total = counted[0]
print("%d/%d direct-call checks" % (total - len(failures), total))
sys.exit(1 if failures else 0)
