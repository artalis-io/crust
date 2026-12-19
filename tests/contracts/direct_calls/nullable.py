#!/usr/bin/env python3
"""M1.2: nullable direct provider application, both routes, the native kernel and the Lean reference.

Nullable-entry providers (their receiver c->req.reader may be null; fixtures/nullable_calls.c) are verified in their
own unit and called directly by `call_nullable`, pinned with `nullable: true`. From the caller's null start (the
receiver null, no root lifetime live) the provider's null-receiver result values apply with the caller's abstract
state unchanged; from a live receiver the common application of its live summary applies (E1's child-state classes
within it). Indirect dispatch through a null receiver stays refused; a nullable provider is never a dispatch target.

Checked:
- accepted callers by both routes, agreeing on graph, kernel graph, binding and premises: a nullable provider with
  a nullable child (both child states), one in S2's shape (dispatching its reader), a routed null result, a nested
  nullable chain; the receipts' receiver-dependent premise dispositions;
- `nullable-summary` by the native kernel and by the Lean reference (the same summary machinery as verification):
  equal null values and live classes; refused for a non-nullable provider;
- refusals by both routes: a non-nullable provider from a nullable caller, a nullable callee pinned without
  `nullable`, a non-nullable callee pinned with it, an undeclared callee write;
- kernel graphs, kernel and Lean: a nullable provider embedded as a dispatch (not direct) target, the wrong term
  keyword, the wrong receiver slot: refused by both;
- injected kernel faults (crust-ir-fault), each observable against the Lean reference: dropped null outcomes, the
  live application at a null receiver, a manufactured record at a null receiver, no E1 filter, a caller fact kept
  after the callee's relevant effect;
- correspondence corruptions (keyword, target, call removed), both checkers independently, identical traces.

Synthetic; not production evidence.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

parser = argparse.ArgumentParser()
for flag in ("crust", "driver", "lean", "system", "clang", "audit", "kernel", "kernel-fault"):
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
import lean_reference  # noqa: E402
from lean_model import model_directory  # noqa: E402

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
IMPORT = [{"function": "sconn_resumed", "argument": 0}]
UNIT, READER = FIX / "nullable_calls.c", FIX / "a/reader.c"
NULLABLE = {"steps": [{"member": "reader", "within": ["req"]}], "nullable": True}
LIVE = {"steps": [{"member": "reader", "within": ["req"]}], "nullable": False}


def row(name, linkage, mode, path=NULLABLE, child=False, inputs=None, exit_relations=REL, **extra):
    r = {"function": name, "linkage": linkage, "evidence": "definition",
         "permissions": [{"parameter": 0, "permission": mode}], "effects": [], "result": {"scalar": True},
         "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                       nullable=child, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                       exit_relations=exit_relations, initialized="len",
                       interface={"slots": SLOTS, "factory": "reader_create"}, path=path)}
    if child:  # a nullable owned child establishes no initialized prefix
        r["entry"].pop("initialized")
    if inputs:
        r["inputs"] = inputs
    r["entry"].update(extra)
    return r


def pin(function, receipt=None, **kw):
    receipt = receipt or {}
    return dict(function=function, linkage="internal", source_sha256=receipt.get("source_sha256") or ZERO,
                graph_sha256=receipt.get("graph_sha256") or ZERO,
                contract_sha256=receipt.get("effective_contracts_sha256") or ZERO, **kw)


def write(rows, tag="c"):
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


def agree(n, r):
    return (n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
            n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and
            strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
            n.get("trusted_premises") == r.get("requires"))


# ---- providers, each verified in its own unit (callers' rows scoped out by placeholder pins)
FEED = row("feed_impl", "internal", "exclusive", path=None, inputs=INPUTS)
FEED["entry"].pop("path")
FEED["entry"]["interface"] = {"slots": SLOTS}
feed_r = native("feed_impl", READER, write(pool + [R5, FEED], "feed"))
FEED_PIN = dict(id=0, **pin("feed_impl", feed_r))
check_("the dispatch provider feed_impl is verified in its own unit", feed_r.get("status") == "native_verified",
       str(feed_r.get("reason")))

FLAG = row("peek_flag", "internal", "shared", child=True, accesses=[WRITE], imports=IMPORT)
OWED = row("peek_owed", "internal", "exclusive", inputs=INPUTS, accesses=[WRITE], imports=IMPORT,
           interface={"slots": SLOTS, "providers": [FEED_PIN], "factory": "reader_create"})
MARK = row("mark_owed", "internal", "shared", path=LIVE, accesses=[WRITE], imports=IMPORT)


def callee_pin(name, rows, providers=()):
    r = native(name, UNIT, write(rows, "own"), providers)
    return r, pin(name, r)


flag_r, FLAG_PIN = callee_pin("peek_flag", pool + [R5, FLAG])
owed_r, OWED_PIN = callee_pin("peek_owed", pool + [R5, FEED, OWED], ["0=%s" % READER])
mark_r, MARK_PIN = callee_pin("mark_owed", pool + [R5, MARK])
for name, r in (("peek_flag", flag_r), ("peek_owed", owed_r), ("mark_owed", mark_r)):
    check_("the provider %s is verified in its own unit" % name, r.get("status") == "native_verified",
           str(r.get("reason")))
check_("peek_flag and peek_owed are nullable-entry providers (their graphs declare entry_root_nullable); mark_owed "
       "is not", "entry_root_nullable" in (flag_r.get("lowering") or {}).get("ir", "") and
       "entry_root_nullable" in (owed_r.get("lowering") or {}).get("ir", "") and
       "entry_root_nullable" not in (mark_r.get("lowering") or {}).get("ir", ""))

# the nested provider h_flag (nullable) calls peek_flag (nullable)
H = row("h_flag", "internal", "shared", child=True, accesses=[WRITE],
        calls=[dict(FLAG_PIN, id=5, argument=0, nullable=True)])
h_r, H_PIN = callee_pin("h_flag", pool + [R5, FLAG, H], ["5=%s" % UNIT])
check_("the nested nullable provider h_flag (calling peek_flag by call_nullable) is verified in its own unit",
       h_r.get("status") == "native_verified" and
       "call_nullable" in (h_r.get("lowering") or {}).get("ir", ""), str(h_r.get("reason")))


def caller(name, callee_row, callee_pin_, child=False, nullable=True, inputs=None, accesses=(WRITE,),
           exit_relations=REL, callee_rows=(), target=5):
    c = row(name, "external", "exclusive", child=child, inputs=inputs, accesses=list(accesses),
            exit_relations=exit_relations, calls=[dict(callee_pin_, id=target, argument=0,
                                                       **({"nullable": True} if nullable else {}))])
    return pool + [R5, *callee_rows, callee_row, c]


CASES = {
    "conn_flag": (caller("conn_flag", FLAG, FLAG_PIN, child=True), ["5=%s" % UNIT]),
    "conn_peek": (caller("conn_peek", OWED, OWED_PIN, inputs=INPUTS, callee_rows=[FEED]),
                  ["5=%s" % UNIT, "0=%s" % READER]),
    "conn_peek_test": (caller("conn_peek_test", OWED, OWED_PIN, inputs=INPUTS, callee_rows=[FEED]),
                       ["5=%s" % UNIT, "0=%s" % READER]),
    # nested: h_flag calls peek_flag as target 5; conn_h calls h_flag as target 6 (distinct ids in the tree)
    "conn_h": (caller("conn_h", H, H_PIN, child=True, callee_rows=[FLAG], target=6), ["6=%s" % UNIT, "5=%s" % UNIT]),
}
accepted = {}
for name, (rows, provs) in CASES.items():
    p = write(rows)
    n, r = native(name, UNIT, p, provs), reference(name, UNIT, p, provs)
    accepted[name] = (n, r, p)
    check_("%s: native_verified and verified_with_trust (Lean accepted)" % name,
           n.get("status") == "native_verified" and r.get("status") == "verified_with_trust" and
           (r.get("witness") or {}).get("verdict") == "accepted",
           "%s | %s" % ((n.get("reason") or "")[:200], (r.get("reason") or "")[:200]))
    check_("%s: both routes agree on graph, kernel graph, binding and premises" % name, agree(n, r))
    ir = (n.get("lowering") or {}).get("ir", "")
    check_("%s: the call is `call_nullable` (no plain `call`)" % name,
           any(l.split()[:1] == ["call_nullable"] for l in ir.splitlines()) and
           not any(l.split()[:1] == ["call"] for l in ir.splitlines()))
    binding = [c for d in n.get("dispatch_providers") or [] for c in d.get("binding", [])]
    check_("%s: the binding records the call's nullable-entry declaration as the callee's" % name,
           "the call's nullable-entry declaration is the callee's" in binding)
    record = [x for d in n.get("dispatch_providers") or [] for x in d.get("premises", [])]
    e_rows = [x for x in record if "=crust.entry.E" in x["premise"]]
    check_("%s: every callee record premise (E row) is discharged for the live receiver only; path, write and "
           "import premises unqualified" % name,
           bool(e_rows) and all("live receiver only" in x["reason"] for x in e_rows) and
           all("live receiver only" not in (x["reason"] or "") for x in record if x not in e_rows))

# the routed null result: conn_peek_test routes the null value (1) to its `== 1` branch
ir_test = (accepted["conn_peek_test"][0].get("lowering") or {}).get("ir", "")
check_("conn_peek_test: the result test is on the call (`eq:1`), routing the null value",
       any(l.split()[:1] == ["call_nullable"] and "eq:1" in l for l in ir_test.splitlines()))

# ---- nullable-summary: the native kernel and the Lean reference, from the same summary machinery
reference_dir = lean_reference.resolve(Path(opts.lean), model_directory(Path(opts.lean)))
REF = str(reference_dir.executable)


def lean_cli(args):
    return subprocess.run([REF, *args], capture_output=True, text=True, timeout=600).stdout


def kernel_cli(exe, args=(), text=None, env=None):
    return subprocess.run([exe, *args], input=text, capture_output=True, text=True, timeout=600,
                          env={**os.environ, **(env or {})})


def graph_file(text):
    f = tempfile.NamedTemporaryFile("w", suffix=".ir", delete=False, dir=opts.work)
    f.write(text)
    f.close()
    return f.name


summaries = {}
for name, r in (("peek_flag", flag_r), ("peek_owed", owed_r), ("h_flag", h_r), ("mark_owed", mark_r)):
    g = graph_file(r.get("kernel_ir") or (r.get("lowering") or {}).get("ir", ""))
    k = kernel_cli(opts.kernel, ["--nullable-summary", g]).stdout
    lean_out = lean_cli(["nullable-summary", g])
    summaries[name] = (k, lean_out)
    if name == "mark_owed":
        check_("nullable-summary of the non-nullable mark_owed: refused by the kernel and by Lean",
               '"refused"' in k and '"refused"' in lean_out, k + " | " + lean_out)
    else:
        check_("nullable-summary of %s: accepted, the kernel's equal to Lean's (null values and live classes)" % name,
               '"accepted"' in k and sorted(k.splitlines()) == sorted(lean_out.splitlines()) and
               ('"null_value":"0"' if name == "h_flag" else '"null_value":"1"') in k, k + " | " + lean_out)
check_("peek_flag's live summary has classes from both child states (E1: entry null and live)",
       '"entry":"null"' in summaries["peek_flag"][0] and '"entry":"live"' in summaries["peek_flag"][0])
check_("h_flag (nested) applies peek_flag's null value at its own null start: its own null value is 0",
       '"null_value":"0"' in summaries["h_flag"][0] and '"null_value":"0"' in summaries["h_flag"][1])

# ---- refusals by both routes
REFUSE = [
    ("a non-nullable provider (mark_owed) from a nullable caller without a null test",
     "conn_mark_nullable", caller("conn_mark_nullable", MARK, MARK_PIN, nullable=False), ["5=%s" % UNIT]),
    ("a nullable callee pinned without `nullable`", "conn_flag",
     caller("conn_flag", FLAG, FLAG_PIN, child=True, nullable=False), ["5=%s" % UNIT]),
    ("a non-nullable callee pinned with `nullable`", "conn_mark_nullable",
     caller("conn_mark_nullable", MARK, MARK_PIN, nullable=True), ["5=%s" % UNIT]),
    ("the callee's member write undeclared by the caller (a missing transitive premise)", "conn_flag",
     caller("conn_flag", FLAG, FLAG_PIN, child=True, accesses=()), ["5=%s" % UNIT]),
]
for label, fn, rows, provs in REFUSE:
    p = write(rows)
    n, r = native(fn, UNIT, p, provs), reference(fn, UNIT, p, provs)
    check_("%s: refused by both routes" % label,
           n.get("status") in ("unsupported", "rejected") and r.get("status") in ("unsupported", "rejected"),
           "native %s %r | reference %s %r" % (n.get("status"), (n.get("reason") or "")[:160], r.get("status"),
                                                (r.get("reason") or "")[:160]))


# ---- kernel graphs: the native kernel and the Lean reference on the same text
def kernel_verdict(text, exe=None, fault=None):
    run = kernel_cli(exe or opts.kernel, text=text, env={"CRUST_FAULT_NULLABLE": fault} if fault else None)
    return "accepted" if run.returncode == 0 else "rejected"


def lean_verdict(text):
    out = lean_cli(["invocation", graph_file(text)]).strip()
    return "accepted" if out == "accepted" else "rejected"


flag_kernel = accepted["conn_flag"][0].get("kernel_ir", "")
peek_kernel = accepted["conn_peek"][0].get("kernel_ir", "")
check_("conn_flag's kernel graph: accepted by the native kernel and by Lean",
       kernel_verdict(flag_kernel) == lean_verdict(flag_kernel) == "accepted")
MUTANTS = [
    ("a nullable provider embedded as a dispatch (not direct) target", flag_kernel.replace("provider 5 direct\n",
                                                                                          "provider 5\n", 1)),
    ("the plain `call` keyword for a nullable target", flag_kernel.replace("  call_nullable ", "  call ", 1)),
    ("`call_nullable` naming another slot than the caller's root (receiver identity)",
     flag_kernel.replace("  call_nullable 1 ", "  call_nullable 3 ", 1)),
]
for label, text in MUTANTS:
    check_("kernel graph, %s: changed, and refused by the kernel and by Lean" % label,
           text != flag_kernel and kernel_verdict(text) == lean_verdict(text) == "rejected")


# Fault controls: each injected fault observable (the faulty kernel's verdict differs from the Lean reference's,
# which equals the correct kernel's).
def routed_null_defect(text):
    """The null value (1) routed by `eq:1` to a new block that applies a plain `call` (no transition from the null
    receiver): correct semantics reach it and refuse; dropped null outcomes never reach it."""
    lines = text.splitlines()
    i = next(k for k, l in enumerate(lines) if l.split()[:1] == ["call_nullable"])
    w = lines[i].split()
    last = max((k for k, l in enumerate(lines) if l == "end_provider"), default=0)
    blocks = sum(1 for l in lines[last:] if l.startswith("block "))  # the caller's own blocks
    lines[i] = "  " + " ".join(w[:6] + ["eq:1", w[7], str(blocks), w[9]])
    # forward control flow: the new block's call continues to a final return
    return "\n".join(lines) + "\nblock %d\n  call %s %s - %s %s none %s %d %d\nblock %d\n  return_int 0\n" % (
        blocks, w[1], w[2], w[4], w[5], w[7], blocks + 1, blocks + 1, blocks + 1)


def changed_without_guarantee():
    """conn_peek over peek_owed declaring no exit relation, its reader the appending-in-room provider of unit F
    (len changes, the child is preserved): after the call the caller cannot re-establish its exit relation
    len <= max_size from facts about the old len; a kernel keeping the old symbol (and its facts) would."""
    feed_f = native("feed_impl", FIX / "f/reader.c", write(pool + [R5, FEED], "feedf"))
    pin_f = dict(id=0, **pin("feed_impl", feed_f))
    owed = row("peek_owed", "internal", "exclusive", inputs=INPUTS, accesses=[WRITE], imports=IMPORT,
               interface={"slots": SLOTS, "providers": [pin_f], "factory": "reader_create"})
    owed["entry"].pop("exit_relations")
    r, pn = callee_pin("peek_owed", pool + [R5, FEED, owed], ["0=%s" % (FIX / "f/reader.c")])
    rows = caller("conn_peek", owed, pn, inputs=INPUTS, callee_rows=[FEED], exit_relations=[REL[1]])
    n = native("conn_peek", UNIT, write(rows), ["5=%s" % UNIT, "0=%s" % (FIX / "f/reader.c")])
    return n.get("kernel_ir") or "", n


defect = routed_null_defect(flag_kernel)
relevant, relevant_n = changed_without_guarantee()
check_("the relevant-effect caller (peek_owed guaranteeing no exit relation) is refused by the native route, at "
       "its kernel graph", relevant_n.get("status") in ("rejected", "unsupported") and bool(relevant),
       "%s %s kernel_ir:%d" % (relevant_n.get("status"), str(relevant_n.get("reason"))[:200], len(relevant)))
FAULTS = [
    ("drop-null-values", "dropped null-receiver outcomes (a missing applicable outcome class)", defect),
    ("live-in-null", "the live application at a null receiver (incorrect receiver-state filtering)", flag_kernel),
    ("fabricate-null", "a record identity manufactured at the null receiver", flag_kernel),
    ("skip-e1", "no E1 child-state filter in the live application (incorrect child-state filtering)", flag_kernel),
    ("keep-symbols", "a caller fact kept after the callee's relevant effect (its changed member)", relevant),
]
for fault, label, text in FAULTS:
    correct, lean_v = kernel_verdict(text), lean_verdict(text) if text else "rejected"
    faulty = kernel_verdict(text, opts.kernel_fault, fault)
    check_("fault %s, %s: observable (faulty kernel %s, Lean %s, correct kernel %s)" % (
        fault, label, faulty, lean_v, correct), bool(text) and correct == lean_v and faulty != lean_v)


# ---- correspondence: both checkers independently, identical traces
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


fn_, cp_ = "conn_flag", accepted["conn_flag"][2]
g_ = (accepted["conn_flag"][0].get("lowering") or {}).get("ir", "")
line_ = next((l for l in g_.splitlines() if l.split()[:1] == ["call_nullable"]), "")
w_ = line_.split()
CORR = [("unmutated", g_, True)]
if w_:
    CORR += [("the keyword `call` for the nullable callee", g_.replace(line_, line_.replace("call_nullable", "call", 1)),
              False),
             ("another target id", g_.replace(line_, "  " + " ".join(w_[:2] + ["6"] + w_[3:])), False),
             ("the call removed (its block an edge)", g_.replace(line_, "  edges " + w_[8]), False)]
for label, graph_, ok_ in CORR:
    py_, na_ = trace_pair(graph_, UNIT, fn_, cp_)
    check_("correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py_.get("refused") is None else repr(py_.get("refused")), py_ == na_),
        bool(py_.get("needs")) and py_ == na_ and (py_.get("refused") is None) == ok_)

total = counted[0]
(opts.results / "nullable.json").write_text(json.dumps(
    {"checks": total, "failures": failures, "summaries": summaries,
     "receipts": {k: {"native": v[0].get("status"), "reference": v[1].get("status"),
                      "kernel_graph_sha256": v[0].get("kernel_graph_sha256"),
                      "premises": v[0].get("trusted_premises")} for k, v in accepted.items()}}, indent=1))
print("%d/%d nullable direct-application checks" % (total - len(failures), total))
sys.exit(1 if failures else 0)
