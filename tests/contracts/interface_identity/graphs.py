"""L3a interface identity: graph qualification, native against Lean.

A record's function-pointer table (`interface_table OFFSET SIZE`, the configured byte range) carries an
interface: **established** at a verified factory's export from its function cells, or **premised** at a
provider's entry (`entry_interface OFFSET:DESIGNATOR...`), for the receiver's entry lifetime. A program
carrying an entry interface is admitted only if every record write's byte footprint, from the configured
layout, is disjoint from the table, and every operation's footprint is established. Contract closure
(`closure-exits`, `crust-ir --closure`) gives a consumer premising an interface exactly the producer's.

The graphs are the committed Keel `ee63966` receipts' with interface headers added, and mutations. For
every case the verdicts, exit codes and (for closures) the reports at every return must be identical.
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
root = Path(__file__).resolve().parents[3]
keel = root / "tests/ownership_adoption/keel"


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


def table(text, off=0, size=32):
    return after(text, "typed_record", f"interface_table {off} {size}")


def premised(text, off=0, size=32, slots=SLOTS):
    return after(table(text, off, size), "entry_child", slots)


RAW = {"factory": graph(keel / "alignment/v2/ee63966dcffc/factory.receipt.json"),
       "on_data": graph(keel / "borrowed/ee63966dcffc/buf_on_data.receipt.json"),
       "complete": graph(keel / "borrowed/ee63966dcffc/buf_on_complete.receipt.json"),
       "error": graph(keel / "borrowed/ee63966dcffc/buf_on_error.receipt.json"),
       "destroy": graph(keel / "buf_destroy.receipt.json")}
G = {"factory": table(RAW["factory"]), **{k: premised(v) for k, v in RAW.items() if k != "factory"}}

# Provider verification under an interface: (name, graph, expected native/Lean verdict).
PROVIDERS = [
    ("buf_on_data carrying its interface (child reallocation, install, copy)", G["on_data"], "accepted"),
    ("buf_on_complete carrying its interface", G["complete"], "accepted"),
    ("buf_on_error carrying its interface", G["error"], "accepted"),
    ("buf_destroy carrying its interface (destruction ends the lifetime)", G["destroy"], "accepted"),
    ("a table over the owned member: the replacement's install writes it", premised(RAW["on_data"], 40, 8, "entry_interface 40:0"),
     "rejected"),
    ("an unmodelled table partly overlapping len and cap: their stores write it",
     premised(RAW["on_data"], 52, 8, "entry_interface 52:0"), "rejected"),
    ("a table past the record's bytes", premised(RAW["on_data"], 64, 16, "entry_interface 64:0 72:1"), "unsupported"),
    ("slots that do not tile the table", premised(RAW["on_data"], 0, 32, "entry_interface 0:0 8:1 16:2"), "unsupported"),
    ("slots out of order", premised(RAW["on_data"], 0, 32, "entry_interface 8:1 0:0 16:2 24:3"), "unsupported"),
]

# Closures: (name, producer, consumer, expected verdict, require an "interface" field at every return).
CLOSURES = [
    ("factory export establishes the interface buf_on_data premises", G["factory"], G["on_data"], "accepted", True),
    ("buf_on_data keeps its interface at every return, across reallocation", G["on_data"], G["on_data"], "accepted", True),
    ("buf_on_data to buf_on_complete", G["on_data"], G["complete"], "accepted", True),
    ("buf_on_data to buf_on_error", G["on_data"], G["error"], "accepted", True),
    ("buf_on_data to buf_destroy", G["on_data"], G["destroy"], "accepted", True),
    ("factory to buf_on_complete", G["factory"], G["complete"], "accepted", True),
    ("buf_on_complete to buf_destroy", G["complete"], G["destroy"], "accepted", True),
    ("buf_on_error to buf_destroy", G["error"], G["destroy"], "accepted", True),
    ("a factory leaving a slot unset establishes no interface",
     mutate(G["factory"], "  store_function 1 0 3 192 3 @77\n", ""), G["on_data"], "rejected", False),
    ("a factory storing another designator in a slot establishes a different interface",
     mutate(G["factory"], "store_function 1 0 0 0 0 @74", "store_function 1 0 0 0 1 @74"), G["on_data"], "rejected", False),
    ("a producer premising no interface gives none", RAW["complete"], G["destroy"], "rejected", False),
    ("a consumer premising another binding is not given it", G["on_data"],
     premised(RAW["complete"], 0, 32, "entry_interface 0:3 8:1 16:2 24:0"), "rejected", False),
    ("legacy: neither side declares an interface (no interface field)", RAW["on_data"], RAW["complete"], "accepted", None),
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

    def lean(*args):
        return subprocess.run([opts.lean, "--run", str(work / "Run.lean"), *args], cwd=work, env=env,
                              capture_output=True, text=True, timeout=1800)

    for n, (name, text, expected) in enumerate(PROVIDERS):
        path = work / f"p{n}.ir"
        path.write_text(text)
        native = subprocess.run([opts.kernel], input=text, capture_output=True, text=True, timeout=600)
        nv = "accepted" if native.returncode == 0 else "unsupported" if "CR9" in native.stdout + native.stderr else "rejected"
        lv = lean("invocation", str(path)).stdout.strip()
        ok = nv == lv == expected
        print(f"{'ok  ' if ok else 'FAIL'} provider: {name}: native {nv}, Lean {lv}")
        if not ok:
            print("     native:", (native.stdout + native.stderr).strip()[:200])
            failures.append(name)
    for n, (name, producer, consumer, expected, field) in enumerate(CLOSURES):
        a, b = work / f"a{n}.ir", work / f"b{n}.ir"
        a.write_text(producer)
        b.write_text(consumer)
        native = subprocess.run([opts.kernel, "--closure", str(a), str(b)], capture_output=True, text=True, timeout=600)
        lr = lean("closure-exits", str(a), str(b))
        nl, ll = native.stdout.splitlines(), lr.stdout.splitlines()
        verdict = json.loads(ll[-1])["verdict"] if ll else "<none>"
        same = norm(nl) == norm(ll) and native.returncode == lr.returncode
        returns = [json.loads(x) for x in ll if '"return"' in x and '"null"' not in x and '"E5"' in x]
        if field is None:
            shaped = all("interface" not in r for r in returns)
        elif field:
            shaped = bool(returns) and all(r.get("interface") is True for r in returns)
        else:
            shaped = any(r.get("interface") is False for r in returns)
        ok = same and verdict == expected and shaped
        print(f"{'ok  ' if ok else 'FAIL'} closure: {name}: {verdict} ({'identical' if same else 'DIFFERENT'} reports, "
              f"{len(returns)} returns)")
        if not ok:
            failures.append(name)
total = len(PROVIDERS) + len(CLOSURES)
print(f"{total - len(failures)}/{total} interface identity cases")
sys.exit(1 if failures else 0)
