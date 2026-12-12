"""L1 contract closure: graph qualification of `crust-ir --closure` against Lean `closure-exits`.

A producer's returns (a factory's exports, a borrowed provider's returns with their int value) are
checked against a consumer's entry values premises: the scalars (E8), the relations (E9), the
initialized prefix (E10) and the owned child (E5: nullability, positive extent), over the producer's
own path facts, member by member through the layouts; the declarations (E1-E7 offsets, alignment) by
`exitMatchesEntry` / `entryMatchesEntry`. The graphs are the committed Keel `ee63966` receipts'
(the buffered reader's factory, buf_on_data, buf_on_complete, buf_on_error, buf_destroy) and
mutations of them. Expected verdicts are fixed by hand; for every case the native and Lean reports
must be identical at every return (native-only annotations removed), with the same exit code.

This qualifies the closure check on graphs. It is not production evidence; the source-bound Keel
closure is tests/ownership_adoption/keel_closure.py.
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
cli.add_argument("--modules", type=Path, required=True, help="compiled model directory (LEAN_PATH)")
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
keel = root / "tests/ownership_adoption/keel"


def graph(path):
    d = json.loads(path.read_text())
    return d.get("native", d)["lowering"]["ir"]


G = {"factory": graph(keel / "alignment/v2/ee63966dcffc/factory.receipt.json"),
     "on_data": graph(keel / "borrowed/ee63966dcffc/buf_on_data.receipt.json"),
     "complete": graph(keel / "borrowed/ee63966dcffc/buf_on_complete.receipt.json"),
     "error": graph(keel / "borrowed/ee63966dcffc/buf_on_error.receipt.json"),
     "destroy": graph(keel / "buf_destroy.receipt.json")}


def mutate(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


# buf_on_data without its limit test and its clamp to max_size, and without the limit exit relation: still
# accepted on its own (every copy is within the grown child), but its returns no longer give len <= max_size.
UNGUARDED = mutate(mutate(mutate(G["on_data"], "compare_branch gt v:14 c:0 @18 5 7", "compare_branch gt v:14 c:0 @18 7 7"),
                          "compare_branch gt v:41 c:0 @30 18 20", "compare_branch gt v:41 c:0 @30 20 20"),
                   "exit_relation le_if_positive 4 2 4\n", "")
# The same, keeping the declared limit relation: rejected on its own.
UNGUARDED_DECLARED = mutate(mutate(G["on_data"], "compare_branch gt v:14 c:0 @18 5 7", "compare_branch gt v:14 c:0 @18 7 7"),
                            "compare_branch gt v:41 c:0 @30 18 20", "compare_branch gt v:41 c:0 @30 20 20")

# name, producer, consumer, expected verdict, check on the reports (None: none)
CASES = [
    ("factory to buf_on_data", G["factory"], G["on_data"], "accepted", None),
    ("buf_on_data to itself (append closure)", G["on_data"], G["on_data"], "accepted", "split"),
    ("buf_on_data to buf_on_complete", G["on_data"], G["complete"], "accepted", None),
    ("buf_on_data to buf_on_error", G["on_data"], G["error"], "accepted", None),
    ("buf_on_data to buf_destroy", G["on_data"], G["destroy"], "accepted", None),
    ("factory to buf_on_complete", G["factory"], G["complete"], "accepted", None),
    ("factory to buf_on_error", G["factory"], G["error"], "accepted", None),
    ("buf_on_complete to buf_destroy", G["complete"], G["destroy"], "accepted", None),
    ("buf_on_error to buf_destroy", G["error"], G["destroy"], "accepted", None),
    # Controls.
    ("a shared provider establishes no scalar value: buf_on_complete to buf_on_data", G["complete"], G["on_data"],
     "rejected", lambda r: any(x.get("E8") and not all(x["E8"]) for x in r) and any(x.get("E5") is False for x in r)),
    ("an unconditional len <= max_size is not guaranteed (max_size = 0 is unlimited)", G["on_data"],
     mutate(G["on_data"], "entry_relation le_if_positive 4 2 4", "entry_relation le 2 4"), "rejected",
     lambda r: any(x.get("E9") and not all(x["E9"]) for x in r)),
    ("a reversed relation cap <= len is not guaranteed", G["on_data"],
     mutate(G["on_data"], "entry_relation le 2 3", "entry_relation le 3 2"), "rejected",
     lambda r: any(x.get("E9") and not all(x["E9"]) for x in r)),
    ("the first cap bytes are not established initialized", G["on_data"],
     mutate(G["on_data"], "entry_initialized 2", "entry_initialized 3"), "rejected",
     lambda r: any(x.get("E10") is False for x in r)),
    ("the factory's export does not establish an initialized cap prefix", G["factory"],
     mutate(G["on_data"], "entry_initialized 2", "entry_initialized 3"), "rejected",
     lambda r: any(x.get("E10") is False for x in r)),
    ("a producer accepted on its own (no declared limit relation, limit test skipped) does not close", UNGUARDED,
     G["on_data"], "rejected", lambda r: any(x.get("E9") and not all(x["E9"]) for x in r)),
    ("a producer rejected on its own does not close (producer and closure verdicts)", UNGUARDED_DECLARED,
     G["on_data"], "rejected", lambda r: any(x.get("producer") == "rejected" for x in r)),
    ("a stronger consumer alignment premise is outside the declarations", G["on_data"],
     mutate(G["on_data"], "entry_record 1 0 2 8", "entry_record 1 0 2 16"), "unsupported", None),
    ("a consumer extent member at another offset is outside the declarations", G["on_data"],
     mutate(G["on_data"], "entry_child 3 3 live", "entry_child 3 4 live"), "unsupported", None),
    ("a factory consumer premising another extent member is outside the declarations", G["factory"],
     mutate(G["destroy"], "entry_child 3 3 nullable", "entry_child 3 4 nullable"), "unsupported", None),
    ("a consumer without an entry record is outside the profile", G["on_data"], G["factory"], "unsupported", None),
]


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
    for n, (name, producer, consumer, expected, extra) in enumerate(CASES):
        a, b = work / f"p{n}.ir", work / f"c{n}.ir"
        a.write_text(producer)
        b.write_text(consumer)
        native = subprocess.run([opts.kernel, "--closure", str(a), str(b)], capture_output=True, text=True, timeout=600)
        lean = subprocess.run([opts.lean, "--run", str(work / "Run.lean"), "closure-exits", str(a), str(b)], cwd=work,
                              env=env, capture_output=True, text=True, timeout=1800)
        nl, ll = native.stdout.splitlines(), lean.stdout.splitlines()
        verdict = json.loads(ll[-1])["verdict"] if ll else "<none>"
        # A rejected producer: native exploration stops at its first violation, so only the producer and closure
        # verdicts are compared; otherwise every return.
        producer_rejected = '{"producer":"rejected"}' in ll
        compared = (lambda x: x[-2:]) if producer_rejected else (lambda x: x)
        same = norm(compared(nl)) == norm(compared(ll)) and native.returncode == lean.returncode
        reports = [json.loads(x) for x in ll[:-1]] if ll else []
        if extra is not None and extra != "split" and not producer_rejected:
            assert all(r.get("producer") != "rejected" for r in reports)
        detail = ""
        ok = same and verdict == expected
        if ok and extra == "split":
            values = sorted({r["return"] for r in reports if "return" in r})
            accepted = all(r.get("E5") and all(r.get("E8", [])) and all(r.get("E9", [])) and r.get("E10") is not False
                           for r in reports if "return" in r)
            counts = {v: sum(r.get("return") == v for r in reports) for v in values}
            detail = f" returns {counts}"
            ok = values == ["-1", "0"] and accepted
        elif ok and extra is not None:
            ok = extra(reports)
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {verdict} (native {native.returncode}, Lean {lean.returncode}, "
              f"{'identical' if same else 'DIFFERENT'} reports, {len(ll)} lines){detail}")
        if not ok:
            failures.append(name)
print(f"{len(CASES) - len(failures)}/{len(CASES)} closure graph cases")
sys.exit(1 if failures else 0)
