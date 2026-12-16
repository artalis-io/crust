"""L3b modular dispatch: graph qualification, native against Lean.

A caller's `dispatch SLOT RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO` is an indirect call through the
receiver's own interface, admitted only when the interface (the receiver's entry lifetime's) binds the slot to
the provider, the caller holds the permission the provider needs, the provider's entry premises hold there,
the claimed current symbols are the members' and the fresh ones unused, and every argument meets its formal. It
applies the provider's summary, derived from the provider's own verified return states (`dispatch-summary`):
one outcome per class (returned value x child kept / replaced / null), never merged, and per assignment of its
conditional exit relations. A consuming provider (destruction) ends the record's lifetime and the permission.

The provider graphs are the committed Keel `ee63966` receipts' with their premised interface; the callers are
synthetic. For every case the verdicts must agree and, for borrowed callers, every return state.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--kernel", required=True)
cli.add_argument("--lean", required=True)
cli.add_argument("--modules", type=Path, required=True)
opts = cli.parse_args()
keel = Path(__file__).resolve().parents[3] / "tests/ownership_adoption/keel"


def graph(path):
    d = json.loads(path.read_text())
    return d.get("native", d)["lowering"]["ir"]


def after(text, prefix, line):
    lines = text.splitlines(keepends=True)
    k = max(i for i, l in enumerate(lines) if l.startswith(prefix))
    return "".join(lines[:k + 1] + [line + "\n"] + lines[k + 1:])


def mutate(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


SLOTS = "entry_interface 0:0 8:1 16:2 24:3"


def premised(text, slots=SLOTS):
    return after(after(text, "typed_record", "interface_table 0 32"), "entry_child", slots)


P = {"on_data": premised(graph(keel / "borrowed/ee63966dcffc/buf_on_data.receipt.json")),
     "complete": premised(graph(keel / "borrowed/ee63966dcffc/buf_on_complete.receipt.json")),
     "destroy": premised(graph(keel / "buf_destroy.receipt.json"))}
# E1 admission correction: completion's verified graph with one `size` input (unused), so the child-state agreement
# is exercised with zero (completion), one (this) and two (on_data) provider inputs.
P["complete1"] = mutate(mutate(P["complete"], "receiver shared\n",
                               "receiver shared\nprovider_input 1 size\npath_facts 4\ninput_value 1 5 6\n"),
                        "slot 3 owner\n", "slot 3 owner\nslot 4 facts\nslot 5 extent\nslot 6 symbol\n")

RECORD = "typed_record 0 72 8 64 desc:64:32:8 own:64:40:8 ulong:64:48:8 ulong:64:56:8 ulong:64:64:8\ninterface_table 0 32\n"
BORROWED = """crust-ir 1
scalar_function int 32
{record}aggregate_borrow 1 0 3
owned_field 3 0 1
entry_record 1 0 2 8
entry_descriptor 0 0
entry_child 3 3 live
{slots}
receiver {mode}
{nullable}entry_scalar 2 7
entry_scalar 3 8
entry_scalar 4 9
entry_relation le 2 3
entry_relation le_if_positive 4 2 4
exit_relation le 2 3
exit_relation le_if_positive 4 2 4
entry_initialized 2
provider_input 1 byte_source
provider_input 2 size
source_region 1 2
source_disjoint 1
{unshared}path_facts 4
input_value 2 5 6
allocator_instance 0
size_bits 64
extent_literal 2 72
""" + "".join(f"slot {i} {k}\n" for i, k in enumerate(
    ["allocator", "owner", "symbol", "owner", "facts", "extent", "symbol", "symbol", "symbol", "symbol", "symbol",
     "symbol", "symbol"]))
CONSUMED = """crust-ir 1
scalar_function void 32
{record}aggregate_drop 1 0 3
owned_field 3 0 1
entry_record 1 0 2 8
entry_descriptor 0 0
entry_child 3 3 nullable
{slots}
path_facts 4
allocator_instance 0
size_bits 64
extent_literal 2 72
""" + "".join(f"slot {i} {k}\n" for i, k in enumerate(["allocator", "owner", "symbol", "owner", "facts"]))


def providers(**ids):
    return "".join(f"provider {i}\n{P[name].rstrip()}\nend_provider\n" for name, i in ids.items())


def borrowed(body, mode="exclusive", slots=SLOTS, unshared=True, provs=None, record=RECORD, nullable=False,
             extra="", child="live"):
    head = BORROWED.format(record=record, slots=slots, mode=mode, unshared="source_unshared 1\n" if unshared else "",
                           nullable="entry_root_nullable\n" if nullable else "")
    head = head.replace("entry_child 3 3 live", "entry_child 3 3 " + child) + extra
    return head + (provs if provs is not None else providers(on_data=0, complete=1)) + body


APPEND = "block 0\n  dispatch 0 1 0 s:1,v:5 7,8,9 10,11,12 lt:0 @10 1 2\nblock 1\n  return_int -1\nblock 2\n  return_int 0\n"
APPEND_COMPLETE = ("block 0\n  dispatch 0 1 0 s:1,v:5 7,8,9 10,11,12 lt:0 @10 1 2\nblock 1\n  return_int -1\n"
                   "block 2\n  dispatch 8 1 1 - - - none @11 3 3\nblock 3\n  return_int 0\n")
DESTROY = "block 0\n  dispatch 24 1 3 - - - none @20 1 1\nblock 1\n  return\n"
DESTROY_THEN_COMPLETE = ("block 0\n  dispatch 24 1 3 - - - none @20 1 1\nblock 1\n  dispatch 8 1 1 - - - none @21 2 2\n"
                         "block 2\n  return\n")

# L3d: a nullable entry root. The actual null test selects the alternative; the null alternative premises
# nothing and every return from it leaves nothing live; no dispatch is admitted on it.
TESTED = ("block 0\n  present 1 @9 1 4\nblock 1\n  dispatch 0 1 0 s:1,v:5 7,8,9 10,11,12 lt:0 @10 2 3\n"
          "block 2\n  return_int -1\nblock 3\n  edges 4\nblock 4\n  return_int 0\n")
INVERTED = TESTED.replace("present 1 @9 1 4", "present 1 @9 4 1")
NULL_REFUSES = TESTED.replace("block 4\n  return_int 0", "block 4\n  return_int -1")


def nullable_provider():
    text = P["on_data"].rstrip()
    return "provider 0\n" + text.replace("receiver exclusive\n", "receiver exclusive\nentry_root_nullable\n", 1) + \
        "\nend_provider\n"


# L3 review: the caller's frame. A fact about an unrelated input established before a dispatch survives it (the
# checked `len + 1` after the call is admitted only by it); a stale entry relation between the receiver's
# members never vouches for their fresh symbols after the call.
FRAME = ("block 0\n  compare_branch gt v:5 c:100 @9 1 2\nblock 1\n  return_int -1\n"
         "block 2\n  dispatch 0 1 0 s:1,v:5 7,8,9 10,11,12 lt:0 @10 3 4\nblock 3\n  return_int -1\n"
         "block 4\n  value_add 13 v:5 c:1 14 @12\n  return_int 0\n")
UNFACTED = ("block 0\n  dispatch 0 1 0 s:1,v:5 7,8,9 10,11,12 lt:0 @10 1 2\nblock 1\n  return_int -1\n"
            "block 2\n  value_add 13 v:5 c:1 14 @12\n  return_int 0\n")
EXTRA = "slot 13 extent\nslot 14 symbol\n"
COMPLETE_ONLY = "block 0\n  dispatch 8 1 1 - - - none @11 1 1\nblock 1\n  return_int 0\n"


def weak_provider():
    text = "\n".join(l for l in P["on_data"].rstrip().splitlines() if not l.startswith("exit_relation "))
    return "provider 0\n" + text + "\nend_provider\n" + providers(complete=1)


# E1 admission correction: the child-state agreement (store null exactly when no child lifetime is live) is a
# separate admission conjunct, enforced whatever the number of provider inputs. A borrowed exclusive caller with a
# nullable child may release it through its member (store vacant, history retired) and then null the member; the
# released-not-nulled state is the one reachable disagreement, and a dispatch there is refused.
RELEASE = ("  shared 1 13 @10\n  load_descriptor 13 0 0 256 0 @10\n  end 13 @10\n  define_int 0 @10\n"
           "  release_sized 3 0 member 0 3 ulong 64 448 1 3 @10\n")


def after_release(dispatch, null):
    """The nullable child tested; on its live branch released (and nulled when `null`); then the dispatch."""
    if null:
        return ("block 0\n  present 3 @9 1 2\nblock 1\n" + RELEASE + "  set_null 3 @10\n  edges 2\n"
                "block 2\n  " + dispatch + " @11 3 3\nblock 3\n  return_int 0\n")
    return ("block 0\n  present 3 @9 1 2\nblock 1\n" + RELEASE + "  " + dispatch + " @11 3 3\n"
            "block 2\n  edges 3\nblock 3\n  return_int 0\n")


def nullable_caller(body, provs=None):
    return borrowed(body, child="nullable", extra="slot 13 loan\n", provs=provs).replace("entry_initialized 2\n", "", 1)


ZERO, ONE, TWO = "dispatch 8 1 1 - - - none", "dispatch 8 1 1 v:5 - - none", "dispatch 0 1 0 s:1,v:5 7,8,9 10,11,12 lt:0"
ONE_PROVS = providers(on_data=0, complete1=1)
COMPLETE1_ONLY = "block 0\n  dispatch 8 1 1 v:5 - - none @11 1 1\nblock 1\n  return_int 0\n"
E1_ADMISSION = [
    ("E1 admission, zero inputs: a consistent live child", borrowed(COMPLETE_ONLY), "accepted", None),
    ("E1 admission, zero inputs: consistent live and null child states", nullable_caller(COMPLETE_ONLY), "accepted",
     "entry"),
    ("E1 admission, zero inputs: the child released and nulled (consistent), then the dispatch",
     nullable_caller(after_release(ZERO, True)), "accepted", None),
    ("E1 admission, zero inputs: the child released, not nulled (store vacant, history retired): refused",
     nullable_caller(after_release(ZERO, False)), "rejected", None),
    ("E1 admission, one input: a consistent live child", borrowed(COMPLETE1_ONLY, provs=ONE_PROVS), "accepted", None),
    ("E1 admission, one input: consistent live and null child states", nullable_caller(COMPLETE1_ONLY, ONE_PROVS),
     "accepted", "entry"),
    ("E1 admission, one input: the child released and nulled (consistent), then the dispatch",
     nullable_caller(after_release(ONE, True), ONE_PROVS), "accepted", None),
    ("E1 admission, one input: the child released, not nulled: refused",
     nullable_caller(after_release(ONE, False), ONE_PROVS), "rejected", None),
    ("E1 admission, two inputs: a consistent live child", borrowed(APPEND), "accepted", "classes"),
    ("E1 admission, two inputs: the null child state refused by E5 (on_data premises a live child)",
     nullable_caller(APPEND), "rejected", None),
    ("E1 admission, two inputs: the child released, not nulled: refused",
     nullable_caller(after_release(TWO, False)), "rejected", None),
]

# M1: direct calls (`call RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO`) of qualified direct targets
# (`provider ID direct`), applied through the same summaries and the same application as a dispatch; only target
# resolution differs (the direct-target table, not the receiver's interface slot).
def direct(**ids):
    return "".join(f"provider {i} direct\n{P[name].rstrip()}\nend_provider\n" for name, i in ids.items())


CALL_COMPLETE = "block 0\n  call 1 1 - - - none @11 1 1\nblock 1\n  return_int 0\n"
CALL_APPEND = ("block 0\n  call 1 0 s:1,v:5 7,8,9 10,11,12 lt:0 @10 1 2\nblock 1\n  return_int -1\n"
               "block 2\n  return_int 0\n")
CALL_THEN_DISPATCH = ("block 0\n  call 1 2 v:5 - - none @11 1 1\nblock 1\n  dispatch 8 1 1 - - - none @12 2 2\n"
                      "block 2\n  return_int 0\n")


def nested_callee(provs=None):
    """M1 nesting: a borrowed callee that itself dispatches completion (its own embedded target), without entry
    scalars, relations or inputs; embedded in a caller as a direct target (depth 2 below the caller)."""
    text = borrowed(COMPLETE_ONLY, provs=providers(complete=1) if provs is None else provs)
    drop = ("provider_input ", "source_region ", "source_disjoint ", "source_unshared ", "input_value ",
            "entry_scalar ", "entry_relation ", "exit_relation ", "entry_initialized ")
    return "".join(line + "\n" for line in text.splitlines() if not line.startswith(drop))


CALL_NESTED = "block 0\n  call 1 1 - - - none @10 1 1\nblock 1\n  return_int 0\n"
CALLS = [
    ("M1: a nested direct call: the direct callee itself dispatches completion (depth 2)",
     borrowed(CALL_NESTED, provs=providers(on_data=0) + "provider 1 direct\n" + nested_callee().rstrip() +
              "\nend_provider\n"), "accepted", None),
    ("M1 control: the nested callee's own target removed (its summary is refused)",
     borrowed(CALL_NESTED, provs=providers(on_data=0) + "provider 1 direct\n" + nested_callee(provs="").rstrip() +
              "\nend_provider\n"), "unsupported", None),
    ("M1: a direct call of completion (zero inputs) from a live child", borrowed(CALL_COMPLETE, provs=providers(on_data=0) +
     direct(complete=1)), "accepted", None),
    ("M1: a direct call of completion from a nullable child: both child states, entry-conditioned",
     nullable_caller(CALL_COMPLETE, providers(on_data=0) + direct(complete=1)), "accepted", "entry"),
    ("M1: a direct call of on_data (two inputs, result test): kept and replaced classes",
     borrowed(CALL_APPEND, provs=direct(on_data=0) + providers(complete=1)), "accepted", "classes"),
    ("M1: a direct call and a dispatch in one caller (completion as both kinds of target)",
     borrowed(CALL_THEN_DISPATCH, provs=providers(on_data=0, complete=1) + direct(complete1=2)), "accepted", None),
    # controls
    ("M1 control: a call of a provider embedded only as a dispatch target (not a direct target)",
     borrowed(CALL_COMPLETE, provs=providers(on_data=0, complete=1)), "rejected", None),
    ("M1 control: a call of an id with no embedded provider",
     borrowed(CALL_COMPLETE.replace("call 1 1", "call 1 7"), provs=providers(on_data=0) + direct(complete=1)),
     "rejected", None),
    ("M1 control: a direct exclusive target from a shared caller (no permission)",
     borrowed(CALL_APPEND, mode="shared", provs=direct(on_data=0) + providers(complete=1)), "rejected", None),
    ("M1 control: a fresh symbol that is an extent literal (Gap A, for a call)",
     borrowed(CALL_APPEND.replace("7,8,9 10,11,12", "7,8,9 10,11,2"), provs=direct(on_data=0) + providers(complete=1)),
     "rejected", None),
    ("M1 control: a call of on_data from a nullable child (its null state refused by E5)",
     nullable_caller(CALL_APPEND, direct(on_data=0) + providers(complete=1)), "rejected", None),
]

# name, caller graph, expected verdict, check on the return states (None: none)
CASES = [
    ("frame: a fact about an unrelated input survives the dispatch (len <= 100 admits len + 1)",
     borrowed(FRAME, extra=EXTRA), "accepted", None),
    ("frame control: without that fact, len + 1 after the dispatch is not admitted", borrowed(UNFACTED, extra=EXTRA),
     "rejected", None),
    ("stale facts: a provider without exit relations; the entry relation len <= cap does not hold of the fresh "
     "symbols", borrowed(APPEND, provs=weak_provider()), "rejected", None),
    # E1: a caller whose child may be null is admitted at both of its entry states, and each gets only the classes
    # of its own child state (completion: retained from the live state, null from the null one). This caller also
    # declares an initialized prefix, which its null alternative cannot establish at its own return: rejected for
    # that exit obligation, not by admission (formerly recorded as a limitation of admission).
    ("a caller premising a nullable child and an initialized prefix: the null alternative's prefix (rejected)",
     borrowed(COMPLETE_ONLY, child="nullable"), "rejected", None),
    ("E1: a caller premising a nullable child dispatches completion from both of its child states",
     borrowed(COMPLETE_ONLY, child="nullable").replace("entry_initialized 2\n", "", 1), "accepted", "entry"),
    ("a nullable root, tested before the dispatch: both alternatives", borrowed(TESTED, nullable=True), "accepted",
     None),
    ("a nullable root, the null alternative returning -1", borrowed(NULL_REFUSES, nullable=True), "accepted", None),
    ("a live root with the same test (its null branch unreachable)", borrowed(TESTED), "accepted", None),
    ("a nullable root dispatched without its null test", borrowed(APPEND, nullable=True), "rejected", None),
    ("a nullable root with the test inverted: the dispatch on the null alternative",
     borrowed(INVERTED, nullable=True), "rejected", None),
    ("a provider premising a nullable root (a provider's receiver is premised live)",
     borrowed(TESTED, nullable=True, provs=nullable_provider()), "unsupported", None),
    ("append through dispatch: 0 with the child kept and with it replaced, -1 with it kept", borrowed(APPEND), "accepted",
     "classes"),
    # L3 review: completion's summary has a null-child class (from its null-child entry). A null outcome ends the
    # caller's child (formerly accepted: the null class left the caller's child live, unsoundly; then rejected, as
    # the class applied to a live child too). E1: the class comes only from the null entry, so it is applicable only
    # to a caller whose child is null; this caller's child is live, and completion keeps it.
    ("append, then completion: completion's null class is not applicable to a live child (E1)",
     borrowed(APPEND_COMPLETE), "accepted", None),
    ("destruction through dispatch from the owning caller", CONSUMED.format(record=RECORD, slots=SLOTS) +
     providers(complete=1, destroy=3) + DESTROY, "accepted", None),
    # controls
    ("an exclusive provider from a shared loan: no permission", borrowed(APPEND, mode="shared"), "rejected", None),
    ("destruction from a borrowed caller: no ownership", borrowed(DESTROY.replace("return\n", "return_int 0\n"),
     provs=providers(on_data=0, destroy=3)), "rejected", None),
    ("a dispatch after destruction: the lifetime and permission ended", CONSUMED.format(record=RECORD, slots=SLOTS) +
     providers(complete=1, destroy=3) + DESTROY_THEN_COMPLETE, "rejected", None),
    ("the slot of another provider (on_complete's) named for on_data",
     borrowed(APPEND.replace("dispatch 0 1 0", "dispatch 8 1 0")), "rejected", None),
    ("a receiver whose interface binds the slot elsewhere", borrowed(APPEND, slots="entry_interface 0:1 8:0 16:2 24:3"),
     "rejected", None),
    ("a provider premising another interface", borrowed(APPEND, provs="provider 0\n" + premised(
        graph(keel / "borrowed/ee63966dcffc/buf_on_data.receipt.json"), "entry_interface 0:0 8:2 16:1 24:3").rstrip() +
        "\nend_provider\n"), "rejected", None),
    ("current symbols claimed in the wrong order", borrowed(APPEND.replace("7,8,9 10", "8,7,9 10")), "rejected", None),
    # Gap A (L3 admission and soundness bridge closure): a fresh symbol is never an extent literal (its rows would
    # read the provider's post-call value as the literal's constant).
    ("a fresh symbol that is an extent literal (72 for max_size)",
     borrowed(APPEND.replace("7,8,9 10,11,12", "7,8,9 10,11,2")), "rejected", None),
    ("a fresh symbol that is a current one", borrowed(APPEND.replace("10,11,12", "7,11,12")), "rejected", None),
    ("a byte source without the caller's unshared premise", borrowed(APPEND, unshared=False), "rejected", None),
    ("a provider that is not verified (no R5: its prefix obligation fails) is refused",
     borrowed(APPEND, provs="provider 0\n" + mutate(P["on_data"], "resize_preserves_prefix\n", "").rstrip() +
              "\nend_provider\n"), "unsupported", None),
    ("a provider with a stronger contract (an unconditional len <= max_size) substituted: premise not met",
     borrowed(APPEND, provs="provider 0\n" + mutate(P["on_data"], "entry_relation le_if_positive 4 2 4",
                                                   "entry_relation le 2 4").rstrip() + "\nend_provider\n"),
     "rejected", None),
    ("a provider guaranteeing less (no limit exit relation) substituted: admitted, but the caller's own limit "
     "obligation is then not established",
     borrowed(APPEND, provs="provider 0\n" + mutate(P["on_data"], "exit_relation le_if_positive 4 2 4\n", "").rstrip() +
              "\nend_provider\n"), "rejected", None),
    ("no provider embedded for the id", borrowed(APPEND, provs=providers(complete=1)), "rejected", None),
] + E1_ADMISSION + CALLS


def norm(lines):
    out = []
    for line in lines:
        d = json.loads(line)
        if isinstance(d.get("state"), dict):
            for a in d["state"].get("live", []):
                a.pop("native", None)
        out.append(json.dumps(d, sort_keys=True))
    return sorted(out)


failures = []
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    (work / "Run.lean").write_text("import ResourceCFG\n")

    def lean(*args):
        return subprocess.run([opts.lean, "--run", str(work / "Run.lean"), *args], cwd=work, env=env,
                              capture_output=True, text=True, timeout=1800)

    # The summaries themselves: native and Lean identical, the classes as expected.
    for name, text in P.items():
        path = work / f"{name}.ir"
        path.write_text(text)
        ns = subprocess.run([opts.kernel, "--dispatch-summary", str(path)], capture_output=True, text=True).stdout
        ls = lean("dispatch-summary", str(path)).stdout
        same = sorted(ns.splitlines()) == sorted(ls.splitlines())
        print(f"{'ok  ' if same else 'FAIL'} summary of {name}: {'identical' if same else 'DIFFERENT'}: "
              f"{[json.loads(x) for x in ls.splitlines()][:-1]}")
        if not same:
            failures.append(name)
    for n, (name, text, expected, extra) in enumerate(CASES):
        path = work / f"c{n}.ir"
        path.write_text(text)
        native = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=600)
        nv = ("accepted" if native.returncode == 0 else
              "unsupported" if "CR9" in native.stdout + native.stderr else "rejected")
        lv = lean("invocation", str(path)).stdout.strip()
        ok = nv == lv == expected
        detail = ""
        if ok and nv == "accepted" and "receiver" in text.split("provider")[0]:
            ne = subprocess.run([opts.kernel, "--borrow-exits"], input=text, capture_output=True, text=True).stdout.splitlines()
            le = lean("borrow-exits", str(path)).stdout.splitlines()
            ok = norm(ne) == norm(le)
            detail = f", {len(le) - 1} return states {'identical' if ok else 'DIFFERENT'}"
            if ok and extra == "classes":
                states = [json.loads(x)["state"] for x in le[:-1]]
                kept = sum(s["slots"][3].startswith("owner") for s in states)
                replaced = sum(s["slots"][3].startswith("bytes") for s in states)
                ok = kept == 4 and replaced == 2
                detail += f" (child kept in {kept}, replaced in {replaced})"
            if ok and extra == "entry":
                # E1: one return from each child state, the live child kept, the null one null (never retained)
                states = [json.loads(x)["state"] for x in le[:-1]]
                kept = sum(s["slots"][3].startswith("owner") for s in states)
                replaced = sum(s["slots"][3].startswith("bytes") for s in states)
                ok = len(states) == 2 and kept == 1 and replaced == 0
                detail += f" (child kept in {kept} of {len(states)}, replaced in {replaced})"
        print(f"{'ok  ' if ok else 'FAIL'} {name}: native {nv}, Lean {lv}{detail}")
        if not ok:
            print("     native:", (native.stdout + native.stderr).strip()[:200])
            failures.append(name)
    # E1 admission, direct control: the store/history disagreement in which the store says null while the child's
    # lifetime is live is not reachable by an admitted graph (the member is nulled only when vacant; dispatches and
    # resizes keep the two in step). It is constructed here from each caller's actual live entry state (the child's
    # store binding set to null, its lifetime kept), and admission is evaluated by the Lean model's own definitions:
    # every other condition holds (the receiver is ready, the provider's child premise is met), the agreement does
    # not, and the dispatch is refused, with zero and with one provider input.
    probe = work / "E1Admission.lean"
    probe.write_text("""import ResourceCFG
open CRust.ResourceCFG
def probe (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let some p := decodeCaller text | IO.println "decode failed"
  let some b := p.blocks[0]? | IO.println "no block"
  let some e := p.entryRecord | IO.println "no entry record"
  let some c := e.child | IO.println "no child"
  match b.term with
  | .dispatch slot recv pr args cur fr test _ _ =>
    let some S := p.dispatchTargets.lookup pr | IO.println "no target"
    for q in entryStarts p do
      match evaluateEffects p q b.ops with
      | none => IO.println "effects failed"
      | some F =>
        if (F.history.live c.slot).isSome then
          let F' := {F with store := F.store.set c.slot .null}
          IO.println s!"inputs={S.inputs.length} consistent={dispatchAdmitted p F slot recv pr args cur fr test} \\
ready={receiverReady p F'} child={closureChild p (dispatchStub S) F'} \\
agree={childNullIn p F'.store == childNullAt p F'.history} \\
inconsistent={dispatchAdmitted p F' slot recv pr args cur fr test}"
  | _ => IO.println "not a dispatch"
""")
    direct = []
    for name, text in (("zero inputs", nullable_caller(COMPLETE_ONLY)), ("one input", nullable_caller(COMPLETE1_ONLY, ONE_PROVS))):
        path = work / ("direct-" + name.replace(" ", "-") + ".ir")
        path.write_text(text)
        run = work / ("Direct" + str(len(direct)) + ".lean")
        run.write_text(probe.read_text() + f'#eval probe "{path}"\n')
        out = subprocess.run([opts.lean, str(run)], cwd=work, env=env, capture_output=True, text=True, timeout=1800)
        want = f"inputs={0 if name == 'zero inputs' else 1} consistent=true ready=true child=true agree=false inconsistent=false"
        ok = out.stdout.strip() == want
        print(f"{'ok  ' if ok else 'FAIL'} E1 admission, direct control ({name}): a null store with a live child lifetime "
              f"refused by the agreement alone: {out.stdout.strip() or out.stderr.strip()[:200]}")
        direct.append(ok)
        if not ok:
            failures.append("direct control, " + name)
total = len(CASES) + len(P) + 2
print(f"{total - len(failures)}/{total} dispatch cases")
sys.exit(1 if failures else 0)
