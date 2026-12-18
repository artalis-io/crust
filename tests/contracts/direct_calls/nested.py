#!/usr/bin/env python3
"""M1 (increment 4): nested direct calls, f -> h -> g -> feed_impl, by both routes.

`fixtures/nested.c` defines g (level 2: a declared read and an import in an unmodelled condition, a declared write,
then the dispatch through the reader to `feed_impl`, a provider in `a/reader.c`), h (level 1: a declared write, then
a direct call of g, its result tested) and f (the caller under test: a direct call of h under its own null test of
the path's value). `fixtures/nested_variant.c` is the same unit with g' in place of g: no dispatch, so g''s summary
has no replaced-child class.

Genuine nested application, not flattened execution (proposal §8), each checked:
1. h and g are verified as functions in their own right, by both routes, and pinned by their callers;
2. f's lowered graph holds one `call` of h and no operation of h, g or feed_impl; its kernel graph embeds h's verified
   kernel graph byte for byte, which holds one `call` of g and embeds g's, which holds one `dispatch` to feed_impl and
   embeds feed_impl's verified graph;
3. f's outcome follows the summaries: g' changes the summary classes at g, at h and f's return states (native and
   Lean identical in each); g''s unit under g's pin refuses at h's binding; g' under its own pin re-qualifies h and
   changes f's receipt;
4. f's receipt lists the dependency tree f (0), h (1), g (2), feed_impl (3), each with its pins and definition
   identity, identical in both routes;
5. f's premises carry h's and g's propagated rows with provenance (W cut via g via h, W owed via h, C nconn_resumed
   via g via h, the callee input premises), and every premise of h's receipt is accounted for once.

Then: the §9 route controls (identity, dependencies including cycle evasion and limits, paths, permission, premises,
results), each refused by both routes with the same status; the independent correspondence of f, h and g against
their own graphs and of f's line-preserving variants (`fixtures/nested_correspondence/`), both checkers with
identical traces; and kernel-graph text controls (a nested block removed or duplicated, `direct` dropped, depth 4,
17 occurrences, over 4 MiB), each refused by the native kernel and by Lean.

Synthetic; not production evidence.
"""
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

parser = argparse.ArgumentParser()
for flag in ("crust", "driver", "kernel", "lean", "modules", "system", "clang", "audit"):
    parser.add_argument("--" + flag, required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
parser.add_argument("--jobs", type=int, default=4)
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
SLOTS = {"feed": 0, "destroy": 1}
ZERO = "0" * 64
A = FIX / "a/reader.c"
NESTED, VARIANT = FIX / "nested.c", FIX / "nested_variant.c"
RD = lambda m, level=0: {"level": level, "member": m, "access": "read"}
WR = lambda m, level=0: {"level": level, "member": m, "access": "write"}


def row(name, linkage, nullable, accesses, interface, mode="exclusive", path=None, **extra):
    r = {"function": name, "linkage": linkage, "evidence": "definition",
         "permissions": [{"parameter": 0, "permission": mode}], "effects": [], "result": {"scalar": True},
         "inputs": [SOURCE, {"parameter": 2, "kind": "size"}],
         "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                       nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                       exit_relations=REL, initialized="len",
                       interface=dict({"slots": SLOTS, "factory": "reader_create"}, **interface),
                       path=path or {"steps": [{"member": "reader", "within": ["req"]}], "nullable": nullable},
                       accesses=accesses)}
    r["entry"].update(extra)
    return r


def zpin(fn, linkage="internal"):
    return dict(function=fn, linkage=linkage, source_sha256=ZERO, graph_sha256=ZERO, contract_sha256=ZERO)


def pin_of(fn, receipt, linkage="internal"):
    return dict(function=fn, linkage=linkage, source_sha256=receipt.get("source_sha256") or ZERO,
                graph_sha256=receipt.get("graph_sha256") or ZERO,
                contract_sha256=receipt.get("effective_contracts_sha256") or ZERO)


def provider_row():
    r = {"function": "feed_impl", "linkage": "internal", "evidence": "definition",
         "permissions": [{"parameter": 0, "permission": "exclusive"}], "effects": [], "result": {"scalar": True},
         "inputs": [SOURCE, {"parameter": 2, "kind": "size"}],
         "entry": dict(container="LimitBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
                       nullable=False, extent="cap", scalars=["len", "cap", "max_size"], relations=REL,
                       exit_relations=REL, initialized="len", interface={"slots": SLOTS})}
    return r


def tree(pins, variant=False, g_kw=None, h_kw=None, f_kw=None):
    """The supplied contracts: g's row pins feed_impl (unless g'), h's pins g (id 5), f's pins h (id 6)."""
    g_kw, h_kw, f_kw = dict(g_kw or {}), dict(h_kw or {}), dict(f_kw or {})
    g = row("g", "internal", False, g_kw.pop("accesses", [RD("paused"), WR("cut")]),
            {} if variant else {"providers": [pins["feed_impl"]]}, imports=g_kw.pop("imports", [
                {"function": "nconn_resumed", "argument": 0}]), **g_kw)
    h = row("h", "internal", False, h_kw.pop("accesses", [WR("owed"), RD("paused"), WR("cut")]), {},
            calls=h_kw.pop("calls", [dict(pins["g"], id=5, argument=0)]), **h_kw)
    f = row("f", "external", True, f_kw.pop("accesses", [WR("owed"), RD("paused"), WR("cut")]), {},
            calls=f_kw.pop("calls", [dict(pins["h"], id=6, argument=0)]), **f_kw)
    prov = provider_row()
    return pool + [R5] + ([] if variant else [prov]) + [g, h, f]


def with_pins(rows, function, extra):
    """The row of `function` with extra interface pins (each id bound to a synthetic slot)."""
    rows = json.loads(json.dumps(rows))
    for r in rows:
        if r["function"] == function:
            iface = r["entry"]["interface"]
            iface["slots"] = dict(iface["slots"], **{"x%d" % p["id"]: p["id"] for p in extra})
            iface["providers"] = list(iface.get("providers") or []) + extra
    return rows


def write(rows):
    path = opts.work / ("contracts-" + hashlib.sha256(json.dumps(rows).encode()).hexdigest()[:16] + ".json")
    path.write_text(json.dumps(rows))
    return path


def config():
    out = []
    for i in INCLUDES:
        out += ["-I", str(i)]
    return out + ["--system", opts.system]


def native(function, source, rows, providers=(), extra=()):
    run = subprocess.run([opts.crust, "verify", "--function", function, "--contracts", str(write(rows)), *config(), *extra,
                          *sum((["--provider", p] for p in providers), []), str(source)],
                         capture_output=True, text=True, timeout=7200)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def reference(function, source, rows, providers=(), extra=()):
    run = subprocess.run([opts.driver, "--source", str(source), "--admit-function", function, "--contracts",
                          str(write(rows)), "--lean", opts.lean, *config(), *extra,
                          *sum((["--provider", p] for p in providers), [])],
                         capture_output=True, text=True, timeout=14400)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


failures = []
records = {"genuineness": [], "controls": [], "identity": [], "premises": [], "correspondence": [], "kernel_text": []}


def check_(group, label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail and not ok else ""))
    records[group].append({"check": label, "ok": bool(ok), "detail": detail})
    if not ok:
        failures.append(label)


both_ok = lambda n, r: n.get("status") == "native_verified" and r.get("status") == "verified_with_trust"
P0 = ["0=%s" % A]
P5, P6 = "5=%s" % NESTED, "6=%s" % NESTED

# ---- the chain's qualified evidence, bottom up (each verified as its own function, then pinned)
own = native("feed_impl", A, [*pool, R5, provider_row()])
pins = {"feed_impl": dict(pin_of("feed_impl", own), id=0), "g": zpin("g"), "h": zpin("h")}


def chain(source, variant=False):
    p = dict(pins)
    units = [] if variant else P0
    g = (native("g", source, tree(p, variant), units), reference("g", source, tree(p, variant), units))
    p["g"] = pin_of("g", g[0])
    h = (native("h", source, tree(p, variant), units + ["5=%s" % source]),
         reference("h", source, tree(p, variant), units + ["5=%s" % source]))
    p["h"] = pin_of("h", h[0])
    supplied = units + ["5=%s" % source, "6=%s" % source]
    f = (native("f", source, tree(p, variant), supplied), reference("f", source, tree(p, variant), supplied))
    return p, g, h, f


with ThreadPoolExecutor(2) as ex:
    base_future, var_future = ex.submit(chain, NESTED), ex.submit(chain, VARIANT, True)
    (pins, g, h, f), (vpins, gv, hv, fv) = base_future.result(), var_future.result()
strip = lambda ps: [{k: v for k, v in p.items() if k != "status"} for p in ps or []]
for name, (n, r) in (("g", g), ("h", h), ("f", f), ("g'", gv), ("h'", hv), ("f'", fv)):
    check_("genuineness", "%s: native_verified and verified_with_trust (Lean accepted)" % name,
           both_ok(n, r) and (r.get("witness") or {}).get("verdict") == "accepted",
           "%s %s" % (n.get("reason"), r.get("reason")))
    check_("genuineness", "%s: both routes, the same graph, kernel graph, binding, premises and dependency tree" % name,
           n.get("graph_sha256") == (r.get("source_correspondence") or {}).get("graph_sha256") and
           n.get("kernel_graph_sha256") == r.get("kernel_graph_sha256") and n.get("kernel_ir") == r.get("kernel_ir")
           and strip(n.get("dispatch_providers")) == strip(r.get("dispatch_providers")) and
           n.get("trusted_premises") == r.get("requires") and n.get("dependency_tree") == r.get("dependency_tree"))
if not all(both_ok(*x) for x in (g, h, f, gv, hv, fv)):
    print("the chain is not verified; stopping")
    sys.exit(1)
(g, gr), (h, hr), (f, fr), (gv, _), (hv, _), (fv, _) = g, h, f, gv, hv, fv

# 1. verified separately, pinned: the pins in f's and h's contracts are the receipts' digests
check_("genuineness", "1. h and g verified as their own functions; each pinned by its caller with its receipt's "
       "unit, graph and effective-contract digests",
       pins["g"] == pin_of("g", g) and pins["h"] == pin_of("h", h) and
       (hr.get("source_correspondence") or {}).get("graph_sha256") == h["graph_sha256"] and
       hr.get("effective_contracts_sha256") == h.get("effective_contracts_sha256"))


# 2. structure
def blocks(text):
    """The top-level embedded blocks of a kernel graph: {(id, direct): body}, and the text outside them."""
    out, outside, depth, cur, body = {}, [], 0, None, []
    for t in text.splitlines():
        if depth == 0 and t.startswith("provider "):
            w = t.split()
            cur, body, depth = (int(w[1]), len(w) == 3 and w[2] == "direct"), [], 1
            continue
        if depth:
            if t.startswith("provider "):
                depth += 1
            elif t == "end_provider":
                depth -= 1
                if depth == 0:
                    out.setdefault(cur, []).append("".join(x + "\n" for x in body))
                    continue
            body.append(t)
        else:
            outside.append(t)
    return out, outside


ops = lambda lines, op: [t for t in lines if t.split()[:1] == [op]]
fb, fout = blocks(f["kernel_ir"])
hb, hout = blocks(h["kernel_ir"])
gb, gout = blocks(g["kernel_ir"])
fl = f["lowering"]["ir"].splitlines()
check_("genuineness", "2. f's lowered graph: one `call` of h (id 6), no dispatch and no other call",
       [t.split()[2] for t in ops(fl, "call")] == ["6"] and not ops(fl, "dispatch"))
check_("genuineness", "2. f's kernel graph embeds exactly h's verified kernel graph, as a direct target",
       list(fb) == [(6, True)] and fb[(6, True)] == [h["kernel_ir"]])
check_("genuineness", "2. h's graph: one `call` of g (id 5), no dispatch; it embeds exactly g's verified kernel graph",
       [t.split()[2] for t in ops(hout, "call")] == ["5"] and not ops(hout, "dispatch") and
       list(hb) == [(5, True)] and hb[(5, True)] == [g["kernel_ir"]])
check_("genuineness", "2. g's graph: one `dispatch` to feed_impl (id 0), no call; it embeds feed_impl's verified graph",
       [t.split()[3] for t in ops(gout, "dispatch")] == ["0"] and not ops(gout, "call") and
       list(gb) == [(0, False)] and gb[(0, False)] == [own["lowering"]["ir"] + (
           "" if own["lowering"]["ir"].endswith("\n") else "\n")])

# 3. outcomes follow the summaries
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": opts.modules}
(opts.work / "Run.lean").write_text("import ResourceCFG\n")


def lean(*args):
    return subprocess.run([opts.lean, "--run", str(opts.work / "Run.lean"), *args], cwd=opts.work, env=env,
                          capture_output=True, text=True, timeout=3600)


def text_file(text):
    path = opts.work / ("k-" + hashlib.sha256(text.encode()).hexdigest()[:16] + ".ir")
    path.write_text(text)
    return path


def summary(text):
    path = text_file(text)
    ns = subprocess.run([opts.kernel, "--dispatch-summary", str(path)], capture_output=True, text=True).stdout
    ls = lean("dispatch-summary", str(path)).stdout
    return sorted(ns.splitlines()), sorted(ls.splitlines())


def exits(text):
    path = text_file(text)
    ne = subprocess.run([opts.kernel, "--borrow-exits"], input=text, capture_output=True, text=True).stdout
    le = lean("borrow-exits", str(path)).stdout

    def norm(lines):
        out = []
        for line in lines:
            d = json.loads(line)
            if isinstance(d.get("state"), dict):
                for a in d["state"].get("live", []):
                    a.pop("native", None)
            out.append(json.dumps(d, sort_keys=True))
        return sorted(out)
    return norm(ne.splitlines()), norm(le.splitlines())


classes = {}
for name, text in (("g", g["kernel_ir"]), ("g'", gv["lowering"]["ir"]), ("h", h["kernel_ir"]),
                   ("h'", hv["kernel_ir"])):
    ns, ls = summary(text)
    classes[name] = ls
    check_("genuineness", "3. the summary of %s: native and Lean identical (%d classes)" % (name, len(ls) - 1),
           ns == ls and '{"summary":"accepted"}' in ls, "%s | %s" % (ns, ls))
replaced = lambda ls: sum(json.loads(x).get("child") == "replace" for x in ls)
check_("genuineness", "3. g' changes the classes at g (replaced-child classes: g %d, g' %d) and through h's call "
       "site at h (h %d, h' %d)" % (replaced(classes["g"]), replaced(classes["g'"]), replaced(classes["h"]),
                                     replaced(classes["h'"])),
       replaced(classes["g"]) > 0 and replaced(classes["g'"]) == 0 and replaced(classes["h"]) > 0 and
       replaced(classes["h'"]) == 0)
fe, fle = exits(f["kernel_ir"])
fve, fvle = exits(fv["kernel_ir"])
child_replaced = lambda states: sum(json.loads(s).get("state", {}).get("slots", [None] * 4)[3].startswith("bytes")
                                    for s in states if isinstance(json.loads(s).get("state"), dict))
check_("genuineness", "3. and at f: f's return states native = Lean (%d), f''s native = Lean (%d); the child is "
       "replaced in %d of f's and %d of f''s" % (len(fle) - 1, len(fvle) - 1, child_replaced(fle),
                                                 child_replaced(fvle)),
       fe == fle and fve == fvle and child_replaced(fle) > 0 and child_replaced(fvle) == 0)
sub_n = native("h", NESTED, tree(pins), P0 + ["5=%s" % VARIANT])
sub_r = reference("h", NESTED, tree(pins), P0 + ["5=%s" % VARIANT])
check_("genuineness", "3. g''s unit under g's pin refuses at h's binding (both routes)",
       sub_n.get("status") == sub_r.get("status") == "unsupported" and
       "unit is the pinned one" in (sub_n.get("reason") or "") + (sub_r.get("reason") or ""),
       "%s | %s" % (sub_n.get("reason"), sub_r.get("reason")))
check_("genuineness", "3. g' under its own pin re-qualifies h (h' verified) and changes f's receipt",
       hv.get("status") == "native_verified" and fv.get("kernel_graph_sha256") != f.get("kernel_graph_sha256") and
       fv.get("trusted_premises") != f.get("trusted_premises"))

# the evaluated non-vacuity evidence (tests/contracts/dispatch/nonvacuity) runs on exactly these kernel graphs
NV = T / "dispatch/nonvacuity"
(opts.results / "nested_f.kernel.ir").write_text(f["kernel_ir"])
(opts.results / "nested_variant_f.kernel.ir").write_text(fv["kernel_ir"])
check_("genuineness", "the non-vacuity fixtures are f's and f''s kernel graphs, byte for byte",
       (NV / "nested_f.kernel.ir").exists() and (NV / "nested_f.kernel.ir").read_text() == f["kernel_ir"] and
       (NV / "nested_variant_f.kernel.ir").exists() and
       (NV / "nested_variant_f.kernel.ir").read_text() == fv["kernel_ir"])

# 4. the dependency tree
dt = f.get("dependency_tree") or []
check_("genuineness", "4. f's receipt lists the dependency tree f (0), h (1), g (2), feed_impl (3), each with its "
       "pins and definition identity",
       [(d.get("depth"), d.get("function"), d.get("id")) for d in dt] ==
       [(0, "f", None), (1, "h", 6), (2, "g", 5), (3, "feed_impl", 0)] and
       all(len(d.get("unit_sha256", "")) == 64 and d.get("linkage") for d in dt) and
       [d.get("pins") for d in dt[1:]] == [{k: pins[x][k] for k in ("source_sha256", "graph_sha256", "contract_sha256")}
                                         for x in ("h", "g", "feed_impl")])

# 5. propagated premises with provenance
fp = f.get("trusted_premises") or []
via_h = "[inherited via the direct call of h (target 6) at access-path level 0"
via_g = "[inherited via the direct call of g (target 5) at access-path level 0"
inh = [p for p in fp if via_h in p]
check_("genuineness", "5. W cut from g via h, W owed from h, C nconn_resumed from g via h: each in f's premises "
       "with its provenance",
       any("member cut" in p and via_g in p and p.index(via_g) < p.index(via_h) for p in inh) and
       any("member owed" in p and via_g not in p for p in inh) and
       any(".C0 imported call: nconn_resumed" in p and via_g in p for p in inh))
check_("genuineness", "5. the callee input premises (h's and g's byte source and size) propagated with provenance",
       any("h.at=crust.provider.byte_source." in p for p in inh) and
       any("g.at=crust.provider.byte_source." in p and via_g in p for p in inh) and
       any("h.len=crust.provider.size:" in p for p in inh))
record = (f.get("dispatch_providers") or [{}])[0].get("premises") or []
check_("genuineness", "5. every premise of h's receipt is accounted for once (discharged with its reason, or "
       "propagated), and no propagated row is rendered as established",
       [x["premise"] for x in record] == h.get("trusted_premises") and
       all(x["disposition"] in ("discharged", "propagated") for x in record) and
       all("not established" in p or "not verified" in p or "=crust.provider." in p or "no bound is assumed" in p
           for p in inh))

# ---- route controls (both routes: the same status; each refusal's reason recorded)
copy_unit = opts.work / "nested-copy.c"
shutil.copyfile(NESTED, copy_unit)
H6 = lambda **k: {**pins["h"], "id": 6, "argument": 0, **k}
G5 = lambda **k: {**pins["g"], "id": 5, "argument": 0, **k}
OTHER = hashlib.sha256(b"other").hexdigest()
UNITS = P0 + [P5, P6]
CONTROLS = [
    # identity
    ("identity: a pin for another function", tree(pins, f_kw={"calls": [dict(H6(), function="g")]}), NESTED, UNITS,
     "unsupported", ""),
    ("identity: a unit substitution (h's pin, nested_variant.c's h)", tree(pins), NESTED, P0 + [P5, "6=%s" % VARIANT],
     "unsupported", "unit is the pinned one"),
    ("identity: a graph substitution", tree(pins, f_kw={"calls": [H6(graph_sha256=OTHER)]}), NESTED, UNITS,
     "unsupported", "verified graph is the pinned"),
    ("identity: an effective-contract substitution", tree(pins, f_kw={"calls": [H6(contract_sha256=OTHER)]}), NESTED,
     UNITS, "unsupported", "effective contract is the pinned"),
    ("identity: a nested provider's pin substituted (g's, in h's row)",
     tree(pins, h_kw={"calls": [G5(graph_sha256=OTHER)]}, f_kw={"calls": [H6()]}), NESTED, UNITS, "unsupported", ""),
    ("identity: a call of a function with no pin (f's calls absent)",
     tree(pins, f_kw={"calls": []}), NESTED, P0 + [P5], "unsupported", ""),
    # dependencies (refused from the contracts, before any verification)
    ("dependencies: direct recursion (h pins itself, id 6): refused at contract binding (a function's calls may "
     "not name it)", tree(pins, h_kw={"calls": [dict(H6(), id=6)]}), NESTED, UNITS, "unsupported",
     "contract declaration binding failed"),
    ("dependencies: mutual recursion (g pins f)",
     tree(pins, g_kw={"calls": [dict(zpin("f", "external"), id=7, argument=0)]}), NESTED, UNITS + ["7=%s" % NESTED],
     "unsupported", "dependency cycle"),
    ("dependencies: cycle evasion, h re-pinned under another effective contract (id 7)",
     tree(pins, h_kw={"calls": [G5(), dict(H6(contract_sha256=OTHER), id=7)]}), NESTED, UNITS + ["7=%s" % NESTED],
     "unsupported", "dependency cycle"),
    ("dependencies: cycle evasion, h re-pinned under another verified-graph pin (id 7)",
     tree(pins, h_kw={"calls": [G5(), dict(H6(graph_sha256=OTHER), id=7)]}), NESTED, UNITS + ["7=%s" % NESTED],
     "unsupported", "dependency cycle"),
    ("dependencies: cycle evasion, h's unit supplied again at another path (id 7)",
     tree(pins, h_kw={"calls": [G5(), dict(H6(), id=7)]}), NESTED, UNITS + ["7=%s" % copy_unit],
     "unsupported", "dependency cycle"),
    ("dependencies: depth 4 (feed_impl, at depth 3, pins one more provider)",
     with_pins(tree(pins), "feed_impl", [dict(zpin("q"), id=9)]), NESTED, UNITS + ["9=%s" % A], "unsupported",
     "dependency limit"),
    ("dependencies: 17 embedded graphs by repetition (feed_impl reached through 15 of g's pins: 1 + 1 + 15), "
     "refused before any verification",
     with_pins(tree(pins), "g", [dict(pins["feed_impl"], id=i) for i in range(20, 34)]), NESTED,
     UNITS + ["%d=%s" % (i, A) for i in range(20, 34)], "unsupported", "dependency limit"),
    ("dependencies: the same structure at 16 occurrences passes the limit and proceeds to verification (where g's "
     "synthetic extra slots are refused)",
     with_pins(tree(pins), "g", [dict(pins["feed_impl"], id=i) for i in range(20, 33)]), NESTED,
     UNITS + ["%d=%s" % (i, A) for i in range(20, 33)], "unsupported", "is not verified in its own translation unit"),
    ("dependencies: an id naming two functions (h at 5, g at 5)", tree(pins, f_kw={"calls": [dict(H6(), id=5)]}),
     NESTED, P0 + [P5], "unsupported", "names two functions"),
    ("dependencies: a dependency's unit not supplied", tree(pins), NESTED, P0 + [P6], "unsupported",
     "no translation unit supplied"),
    # paths
    ("paths: the call's argument at another level (the receiver's)", tree(pins, f_kw={"calls": [H6(argument=1)]}),
     NESTED, UNITS, "unsupported", ""),
    ("paths: the callee's path differs (h's member req.reader within another member)",
     tree(pins, h_kw={"path": {"steps": [{"member": "reader", "within": ["res"]}], "nullable": False}}), NESTED, UNITS,
     "unsupported", ""),
    # permission
    ("permission: an exclusive callee under a shared caller", tree(pins, f_kw={"mode": "shared"}), NESTED, UNITS,
     "unsupported-or-rejected", ""),
    # premises
    ("premises: a callee W not declared by the caller (f without cut)",
     tree(pins, f_kw={"accesses": [WR("owed"), RD("paused")]}), NESTED, UNITS, "unsupported",
     "every member write of the callee"),
    ("premises: a callee W declared with another footprint (cut at level 1)",
     tree(pins, f_kw={"accesses": [WR("owed"), RD("paused"), WR("cut", 1)]}), NESTED, UNITS, "unsupported", ""),
    ("premises: a callee C dropped (g's import undeclared)", tree(pins, g_kw={"imports": []}), NESTED, UNITS,
     "unsupported", ""),
]
SOURCE_CONTROLS = [
    ("paths: the call's argument through an alias", FIX / "nested_correspondence/argument_alias.c"),
    ("paths: the callee premised non-null, the call outside the caller's null test",
     FIX / "nested_correspondence/moved_branch.c"),
    ("identity: a same-signature unpinned function called", FIX / "nested_correspondence/unpinned_function.c"),
]


def run_control(item):
    label, rows, source, units, expected, reason = item
    return item, native("f", source, rows, units), reference("f", source, rows, units)


with ThreadPoolExecutor(opts.jobs) as ex:
    results = list(ex.map(run_control, CONTROLS + [(l, tree(pins), s, UNITS, "refused", "") for l, s in
                                                   SOURCE_CONTROLS]))
for (label, _, _, _, expected, reason), n, r in results:
    want = {"unsupported-or-rejected": ("unsupported", "rejected"), "refused": ("unsupported", "rejected")}.get(
        expected, (expected,))
    ok = n.get("status") in want and r.get("status") == n.get("status") and \
        (not reason or (reason in (n.get("reason") or "") and reason in (r.get("reason") or "")))
    check_("controls", "control, %s: %s" % (label, n.get("status")), ok, "native %s %r; reference %s %r" % (
        n.get("status"), (n.get("reason") or "")[:160], r.get("status"), (r.get("reason") or "")[:160]))
    records["controls"][-1].update(native=n.get("reason"), reference=r.get("reason"))


# ---- M1.1 verification identity. A unit's dependency closure is a function of its bytes and the run's
# configuration: quoted includes resolve only through the configured include directories, never the unit's own
# directory. So identical source bytes differ in lowered semantics only through configuration: here the include
# directory supplying paused_result.h (identity/a: 1, identity/b: 2) or -DG_PAUSED_RESULT=3. The pin of the verified
# graph refuses each interchange; the same structure re-pinned under the variant configuration is accepted.
IU = FIX / "identity/nested.c"
CONF = {"a": ["-I", str(FIX / "identity/a")], "b": ["-I", str(FIX / "identity/b")],
        "d": ["-I", str(FIX / "identity/a"), "-D", "G_PAUSED_RESULT=3"]}
gv_ = {k: native("g", IU, tree(pins), P0, extra=v) for k, v in CONF.items()}
gp = {k: pin_of("g", v) for k, v in gv_.items()}
check_("identity", "g verified under three configurations: one unit digest, three different verified graphs",
       all(v.get("status") == "native_verified" for v in gv_.values()) and
       len({v["source_sha256"] for v in gp.values()}) == 1 and len({v["graph_sha256"] for v in gp.values()}) == 3,
       str({k: v.get("reason") for k, v in gv_.items()}))
IDENTITY = [
    ("g pinned under identity/a, the run configured with identity/b", "a", "b", "unsupported",
     "its verified graph is the pinned qualified one"),
    ("g pinned under identity/a, the run configured with -DG_PAUSED_RESULT=3", "a", "d", "unsupported",
     "its verified graph is the pinned qualified one"),
    ("the control: pinned and run under identity/b", "b", "b", "native_verified", ""),
    ("the control: pinned and run under -DG_PAUSED_RESULT=3", "d", "d", "native_verified", ""),
]
for label, pinned, run_, expected, reason in IDENTITY:
    rows = tree(dict(pins, g=gp[pinned]))
    n_ = native("h", IU, rows, P0 + ["5=%s" % IU], extra=CONF[run_])
    r_ = reference("h", IU, rows, P0 + ["5=%s" % IU], extra=CONF[run_])
    want_r = "verified_with_trust" if expected == "native_verified" else expected
    ok = n_.get("status") == expected and r_.get("status") == want_r and (
        not reason or (reason in (n_.get("reason") or "") and reason in (r_.get("reason") or "")))
    check_("identity", "identity, %s: %s" % (label, n_.get("status")), ok, "native %s %r; reference %s %r" % (
        n_.get("status"), (n_.get("reason") or "")[:160], r_.get("status"), (r_.get("reason") or "")[:160]))

# ---- M1.1 premise propagation, audited independently: from the receipts alone, without either route's
# classification. Each premise of each direct callee's receipt must be discharged with the reason its class
# fixes, or propagated: present in the caller's premises exactly once, the callee row followed by its provenance
# hop. Every inherited row of the caller must come from exactly one callee row. Mutated receipts must fail.
import copy  # noqa: E402
import re as _re  # noqa: E402

DISCHARGE = [(r"E(8|9)$", "admission: closureAt"), (r"E(11|12)$", "admission: interfaceClosure"),
             (r"E([1-7]|10)$", "admission: entryMatchesEntry, closureAt, permissionOk"),
             (r"I1$", "identity: caller I1"), (r"N1$", "subsumed: caller N1"), (r"T1$", "subsumed: caller T1")]


def audit(caller, callees):
    """Problems found in `caller`'s premise accounting (an empty list: none)."""
    problems = []
    own = [x for x in caller.get("trusted_premises") or [] if "[inherited via the direct call of" not in x]
    inherited = [x for x in caller.get("trusted_premises") or [] if "[inherited via the direct call of" in x]
    sourced = []
    for dp in caller.get("dispatch_providers") or []:
        if dp.get("kind") != "direct":
            continue
        callee = callees.get(dp["id"])
        if callee is None:
            problems.append("no receipt for direct callee %s" % dp["id"])
            continue
        rows = callee.get("trusted_premises") or []
        if callee.get("graph_sha256") != dp.get("graph_sha256") or callee.get("kernel_ir") is not None and \
                ("provider %d direct\n%s" % (dp["id"], callee["kernel_ir"])) not in (caller.get("kernel_ir") or ""):
            problems.append("callee %s: the receipt is not the embedded, pinned one" % dp["id"])
        if [x["premise"] for x in dp.get("premises") or []] != rows:
            problems.append("callee %s: the record does not list exactly its receipt's premises" % dp["id"])
        level = 0  # the synthetic chain's calls are at level 0
        hop = " [inherited via the direct call of %s (target %d) at access-path level %d; " % (
            dp["function"], dp["id"], level)
        for rec in dp.get("premises") or []:
            row = rec["premise"]
            m = _re.search(r"=crust\.entry\.(\S+)", row)
            key = m.group(1) if m else None
            want = None
            if key:
                want = next((r for pat, r in DISCHARGE if _re.match(pat, key)), None)
                if want is None and _re.match(r"P\d+$", key):
                    want = "composition: P%d" % (int(key[1:]) + level)
                if want is None and _re.match(r"[WC]\d+$", key):
                    want = "propagate:%s%d" % (key[0], int(key[1:]) + level)
            elif row in own:
                want = "subsumed: identical caller premise"
            elif "=crust.provider.byte_source." in row or "=crust.provider.size:" in row:
                want = "propagate:input"
            if want is None:
                problems.append("callee %s: a premise of no known class was accepted: %s" % (dp["id"], row[:80]))
            elif want.startswith("propagate:"):
                suffix = ("instantiated key %s]" % want.split(":")[1]) if want != "propagate:input" else \
                    "a callee input premise, for the call's argument]"
                expected = row + hop + suffix
                if rec["disposition"] != "propagated" or inherited.count(expected) != 1:
                    problems.append("callee %s: %s is not propagated with its provenance" % (dp["id"], row[:60]))
                sourced.append(expected)
            elif rec["disposition"] != "discharged" or rec["reason"] != want:
                problems.append("callee %s: %s discharged as %r, not %r" % (dp["id"], row[:60], rec["reason"], want))
    for x in inherited:
        if sourced.count(x) != 1:
            problems.append("an inherited premise from no callee premise: %s" % x[-120:])
    return problems


audit_callees = lambda over=None: dict({6: h, 5: g}, **(over or {}))
check_("premises", "audit: f's premise accounting, from its receipt and h's", audit(f, {6: h}) == [],
       str(audit(f, {6: h})))
check_("premises", "audit: h's premise accounting, from its receipt and g's", audit(h, {5: g}) == [],
       str(audit(h, {5: g})))
deep = next((x for x in f["trusted_premises"] if via_g in x and via_h in x), None)
prop = next((x for x in f["trusted_premises"] if via_h in x), None)
MUT = []
m = copy.deepcopy(f)
m["trusted_premises"].remove(prop)
MUT.append(("a propagated premise dropped from f's premises", m, {6: h}))
m = copy.deepcopy(f)
rec = next(x for x in m["dispatch_providers"][0]["premises"] if x["disposition"] == "propagated")
rec["disposition"], rec["reason"] = "discharged", "subsumed: caller N1"
m["trusted_premises"] = [x for x in m["trusted_premises"] if not x.startswith(rec["premise"] + " [")]
MUT.append(("an inherited premise turned into a discharged one", m, {6: h}))
m = copy.deepcopy(f)
m["trusted_premises"] = [x if x != deep else x[:x.index(via_g)] + x[x.index(via_h):] for x in m["trusted_premises"]]
MUT.append(("an intermediate provenance hop (via g) removed", m, {6: h}))
m = copy.deepcopy(f)
m["trusted_premises"].append(prop.replace("member owed", "member paused") if "member owed" in prop else prop + " ")
MUT.append(("an inherited premise of no callee premise added", m, {6: h}))
hu = copy.deepcopy(h)
hu["trusted_premises"] = hu["trusted_premises"] + ["h.c=crust.entry.X1 extension: a future premise class"]
m = copy.deepcopy(f)
m["dispatch_providers"][0]["premises"].append({"premise": hu["trusted_premises"][-1], "disposition": "discharged",
                                               "reason": "subsumed: caller N1"})
MUT.append(("an unknown premise class injected into h's receipt (the record accepting it)", m, {6: hu}))
MUT.append(("h's receipt substituted by h''s (another verified unit's summary)", f, {6: hv}))
for label, caller_, callees_ in MUT:
    found = audit(caller_, callees_)
    check_("premises", "audit control, %s: refused (%s)" % (label, found[0][:90] if found else "accepted"), bool(found))

# the routes' own classifications, alone, on the synthetic fixture with an unknown class: both refuse, identically
sys.path.insert(0, str(root / "src/contracts"))
import dispatch_binding as _db  # noqa: E402
fixture = {"premises": hu["trusted_premises"], "caller_premises": [x for x in f["trusted_premises"]
                                                                   if "[inherited via" not in x],
           "function": "h", "id": 6, "level": 0}
(opts.work / "classify-unknown.json").write_text(json.dumps(fixture))
nat = subprocess.run([opts.crust, "classify-premises", str(opts.work / "classify-unknown.json")], capture_output=True,
                     text=True)
try:
    _db.classify_callee_premises(fixture["premises"], set(fixture["caller_premises"]) |
                                 {"no external interference with tracked allocations"}, "h", 6, 0)
    py = None
except _db.Refused as e:
    py = str(e)
nref = (json.loads(nat.stdout or "{}") or {}).get("refused")
check_("premises", "an unknown premise class: both routes' classifications refuse it, identically (%r)" % nref,
       nref is not None and nref == py and "X1" in nref)
fixture_ok = dict(fixture, premises=h["trusted_premises"])
(opts.work / "classify-ok.json").write_text(json.dumps(fixture_ok))
nat = json.loads(subprocess.run([opts.crust, "classify-premises", str(opts.work / "classify-ok.json")],
                                capture_output=True, text=True).stdout or "{}")
pyr, pyi = _db.classify_callee_premises(fixture_ok["premises"], set(fixture_ok["caller_premises"]) |
                                        {"no external interference with tracked allocations"}, "h", 6, 0)
check_("premises", "the control: h's own premises, both classifications identical to f's recorded accounting",
       nat.get("records") == pyr == f["dispatch_providers"][0]["premises"] and nat.get("inherited") == pyi)

# ---- independent correspondence: each checker alone (no lowering), each function against its own graph
def python_trace(graph, source, function, rows):
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [opts.system], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(source, opts.audit, [function], function_contracts=None,
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), function, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda rr, nn, d, o, a=None: container_layout(tx, source, rr, nn, d, o, a),
                  offsets=lambda t, paths: tx.member_offsets(source, t, paths), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def native_trace(graph, source, function, contract_path):
    path = text_file(graph)
    run = subprocess.run([opts.crust, "correspond", "--function", function, "--contracts", str(contract_path),
                          "--graph", str(path), *config(), str(source)], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


contract_path = write(tree(pins))
normalized = [normalize(x) for x in tree(pins)]
lines = NESTED.read_text().count("\n")
CORR = [("f against its own graph", "f", f, NESTED, True), ("h against its own graph", "h", h, NESTED, True),
        ("g against its own graph", "g", g, NESTED, True)] + [
    ("f's variant %s" % p.stem, "f", f, p, False) for p in sorted((FIX / "nested_correspondence").glob("*.c"))]
check_("correspondence", "the six f variants are present and keep every line number",
       len(CORR) == 9 and all(c[3].read_text().count("\n") == lines for c in CORR))
for label, function, receipt, source, ok in CORR:
    graph = receipt["lowering"]["ir"]
    py = python_trace(graph, source, function, in_unit_of(normalized, function))
    na = native_trace(graph, source, function, contract_path)
    good = bool(py.get("needs")) and py == na and (py.get("refused") is None) == ok
    check_("correspondence", "correspondence, %s: %s (traces identical: %s)" % (
        label, "accepted" if py.get("refused") is None else repr(py.get("refused")), py == na), good)


# ---- kernel-graph text controls: the native kernel and Lean (decodeCallerNested) on f's kernel graph, mutated
def judge(text):
    path = text_file(text)
    nk = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=1800)
    nv = "accepted" if nk.returncode == 0 else "unsupported" if "CR9" in nk.stdout + nk.stderr else "rejected"
    return nv, lean("invocation", str(path)).stdout.strip().splitlines()[-1:] or ["none"]


fk = f["kernel_ir"]
gblock = "provider 5 direct\n" + g["kernel_ir"] + "end_provider\n"
hblock = "provider 6 direct\n" + h["kernel_ir"] + "end_provider\n"
feed = own["lowering"]["ir"] + ("" if own["lowering"]["ir"].endswith("\n") else "\n")
assert fk.count(gblock) == 1 and fk.count(hblock) == 1
at0 = fk.index("\nblock 0\n") + 1
deeper = fk.replace("provider 0\n" + feed, "provider 0\n" + feed.replace(
    "\nblock 0\n", "\nprovider 9\n" + feed + "end_provider\nblock 0\n", 1), 1)
TEXT = [
    ("f's kernel graph, unmutated", fk, "accepted"),
    ("g's block removed from h's", fk.replace(gblock, ""), "refused"),
    ("h's block duplicated", fk.replace(hblock, hblock + hblock), "refused"),
    ("`direct` dropped from h's header", fk.replace("provider 6 direct\n", "provider 6\n", 1), "refused"),
    ("depth 4 (a block embedded in feed_impl's)", deeper, "refused"),
    ("17 embedded graphs (h's block repeated under ids 7-10, g's under 12)",
     fk[:at0] + "".join(hblock.replace("provider 6 direct", "provider %d direct" % i, 1) for i in range(7, 11)) +
     gblock.replace("provider 5 direct", "provider 12 direct", 1) + fk[at0:], "refused"),
    ("1 KiB of trailing blank lines (outside the canonical input language: refused by both)", fk + "\n" * 1024,
     "refused"),
    ("over 4 MiB of text (the same padding; outside the canonical input language)", fk + "\n" * (4 * 1024 * 1024 + 1), "refused"),
]
for label, text, expected in TEXT:
    nv, (lv,) = judge(text)
    ok = (nv == lv == "accepted") if expected == "accepted" else (lv == "accepted" and nv != "accepted") \
        if expected == "lean-accepted" else (nv != "accepted" and lv != "accepted")
    check_("kernel_text", "kernel text, %s: native %s, Lean %s" % (label, nv, lv), ok)

(opts.results / "nested.json").write_text(json.dumps(
    {"f": {k: f.get(k) for k in ("graph_sha256", "kernel_graph_sha256", "dependency_tree", "trusted_premises",
                                 "dispatch_providers")},
     "summaries": classes, "records": records}, indent=1, sort_keys=True))
total = sum(len(v) for v in records.values())
print("%d/%d nested direct-call checks" % (total - len(failures), total))
sys.exit(1 if failures else 0)
