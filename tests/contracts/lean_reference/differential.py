#!/usr/bin/env python3
"""The Lean reference model's two execution modes, compared: interpreted (`lean --run`) and compiled (lean_reference).

Every case runs the same command of the model's CLI in both modes. Standard output and exit status must be
byte-identical: verdicts, summaries (the outcome classes), complete return-state listings, admission refusals and
malformed-input refusals.

The bounded standing corpus:
- the production on_body caller (Keel ee63966's kernel graph): its invocation replay, its return states, and its
  provider's summary;
- the nested M1 chain (f -> h -> g -> feed_impl): each level's invocation replay and summary, and f's return states;
- representative dispatch-suite cases (accepted, rejected, unsupported): invocation, and return states where
  accepted;
- malformed inputs outside the canonical input language or the embedded-graph syntax;
- the typed-CFG witness commands the reference route runs (`admit-report`, `admit-complete`) on kernel-derived
  facts.

The compiled reference is the run's pinned one when CRUST_LEAN_REFERENCE_DIR is set (a release run), otherwise the
verified cached one. Agreement is evidence about these executions. It does not prove the compiler correct.
Non-vacuity evidence is not compared here: it is kernel-checked (proofs) or evaluated by `lean` itself
(NonVacuity.lean), never through the CLI. Synthetic and production graphs; qualification evidence.
"""
import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--lean", required=True)
parser.add_argument("--kernel", required=True)
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--results", required=True, type=Path)
opts = parser.parse_args()
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "src/contracts"))
from lean_model import model_directory  # noqa: E402
import lean_reference  # noqa: E402

opts.work.mkdir(parents=True, exist_ok=True)
opts.work.chmod(0o700)   # the model's scratch directory must be private (lean_model)
opts.results.mkdir(parents=True, exist_ok=True)
model = model_directory(opts.lean, ("ResourceCFG",), scratch=opts.work)
reference = lean_reference.resolve(opts.lean, model)
(opts.work / "Run.lean").write_text("import ResourceCFG\n")
ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": f"{model.path}:{opts.work}"}

# ---- a reference is used only if it is the verified compiled form of the pinned model
import os  # noqa: E402
import shutil  # noqa: E402
identity_controls = []


def refused(label, directory, pin=None):
    try:
        lean_reference.verify(directory, model, pin)
        ok = False
    except lean_reference.ReferenceIdentityError as error:
        ok, label = True, f"{label}: refused ({error})"
    identity_controls.append((label, ok))


lean_reference.verify(reference.directory, model, reference.digest)
identity_controls.append(("the verified reference, pinned by its identity digest: accepted", True))
for label, mutate in (
        ("its executable altered (one byte appended)",
         lambda d: open(d / "reference", "ab").write(b"\0")),
        ("its identity naming another model",
         lambda d: (d / "identity.json").write_text((d / "identity.json").read_text().replace(model.key, "0" * 64))),
        ("its identity of another format",
         lambda d: (d / "identity.json").write_text((d / "identity.json").read_text().replace(
             lean_reference.FORMAT, "crust-lean-reference/0")))):
    copy = opts.work / ("tampered-" + str(len(identity_controls)))
    shutil.rmtree(copy, ignore_errors=True)
    shutil.copytree(reference.directory, copy)
    mutate(copy)
    refused(label, copy)
refused("a pin of another identity", reference.directory, "0" * 64)
os.environ["CRUST_LEAN_REFERENCE_MODE"] = "native"
try:
    lean_reference.mode()
    identity_controls.append(("an unknown execution mode: accepted", False))
except lean_reference.ReferenceIdentityError as error:
    identity_controls.append((f"an unknown execution mode: refused ({error})", True))
os.environ["CRUST_LEAN_REFERENCE_MODE"] = "interpreted"
probe = opts.work / "probe.ir"
probe.write_text("hello\n")
result, execution = lean_reference.run(opts.lean, model, opts.work, ["invocation", probe], ENV, 120)
identity_controls.append(("the interpreted mode remains available (lean --run)", execution == {"mode": "interpreted"}
                          and result.stdout.strip() == "unsupported"))
os.environ.pop("CRUST_LEAN_REFERENCE_MODE")
for label, ok in identity_controls:
    print(("ok   " if ok else "FAIL ") + "identity: " + label)

# ---- the corpus
NV = root / "tests/contracts/dispatch/nonvacuity"
on_body = (NV / "on_body.kernel.ir").read_text()
nested_f = (NV / "nested_f.kernel.ir").read_text()


def blocks(text):
    out, depth, cur, buf = {}, 0, None, []
    for line in text.split("\n"):
        w = line.split(" ")
        header = (len(w) == 2 and w[0] == "provider") or (len(w) == 3 and w[0] == "provider" and w[2] == "direct")
        if depth == 0 and header:
            cur, buf, depth = int(w[1]), [], 1
            continue
        if depth:
            if header:
                depth += 1
            elif line == "end_provider":
                depth -= 1
                if depth == 0:
                    out[cur] = "\n".join(buf) + "\n"
                    continue
            buf.append(line)
    return out


h = blocks(nested_f)[6]
g = blocks(h)[5]
feed = blocks(g)[0]
on_body_provider = blocks(on_body)[0]
CASES = [("on_body: invocation replay", on_body, ["invocation"]),
         ("on_body: return states", on_body, ["borrow-exits"]),
         ("on_body: its provider's summary", on_body_provider, ["dispatch-summary"]),
         ("nested f: invocation replay", nested_f, ["invocation"]),
         ("nested f: return states", nested_f, ["borrow-exits"]),
         ("nested h: invocation replay", h, ["invocation"]),
         ("nested h: summary (embeds g, feed_impl)", h, ["dispatch-summary"]),
         ("nested g: summary (embeds feed_impl)", g, ["dispatch-summary"]),
         ("nested feed_impl: summary", feed, ["dispatch-summary"])]

src = (root / "tests/contracts/dispatch/graphs.py").read_text().replace("opts = cli.parse_args()", "opts = None")
ns = {"__file__": str(root / "tests/contracts/dispatch/graphs.py")}
exec(src[:src.index("failures = []")], ns)
chosen = {"accepted": [], "rejected": [], "unsupported": []}
for name, text, expected, _ in ns["CASES"]:
    if len(chosen[expected]) < {"accepted": 4, "rejected": 4, "unsupported": 3}[expected]:
        chosen[expected].append((name, text))
for expected, items in chosen.items():
    for name, text in items:
        CASES.append((f"suite ({expected}): {name}", text, ["invocation"]))
        if expected == "accepted":
            CASES.append((f"suite ({expected}), return states: {name}", text, ["borrow-exits"]))
CASES += [
    ("malformed: blank line", on_body.replace("\n", "\n\n", 1), ["invocation"]),
    ("malformed: indented embedded header", nested_f.replace("\nprovider 6 direct\n", "\n  provider 6 direct\n", 1),
     ["invocation"]),
    ("malformed: stray end_provider", "crust-ir 1\nend_provider\n", ["invocation"]),
    ("malformed: not crust-ir", "hello\n", ["dispatch-summary"]),
    ("malformed: over 1 MiB", on_body + "x\n" * 600000, ["invocation"]),
]
# the typed-CFG witness commands of the reference route, on kernel-derived facts (committed typed graphs)
for rel in ("tests/contracts/symbolic_room/construct.ir", "tests/contracts/symbolic_slice/constructor.ir"):
    text = (root / rel).read_text()
    facts = subprocess.run([opts.kernel, "--witness"], input=text.encode(), capture_output=True, timeout=60)
    if facts.returncode == 0:
        fpath = opts.work / ("facts-%d.txt" % len(CASES))
        fpath.write_bytes(facts.stdout)
        CASES.append((f"typed witness admit-report: {rel}", text, ["admit-report", "<graph>", str(fpath)]))
        CASES.append((f"typed witness admit-complete: {rel}", text, ["admit-complete", "<graph>", str(fpath)]))

# ---- both modes, each case
failures, records = [], []
timing = {"interpreted": 0.0, "compiled": 0.0}
for i, (label, text, command) in enumerate(CASES):
    path = opts.work / f"case-{i}.ir"
    path.write_bytes(text.encode())
    args = [path if a == "<graph>" else a for a in command]
    if "<graph>" not in command:
        args = [*args, path]
    t = time.monotonic()
    a = subprocess.run([opts.lean, "--run", str(opts.work / "Run.lean"), *map(str, args)], cwd=opts.work, env=ENV,
                       capture_output=True, text=True, timeout=600)
    timing["interpreted"] += time.monotonic() - t
    t = time.monotonic()
    b = subprocess.run([str(reference.executable), *map(str, args)], cwd=opts.work,
                       env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"}, capture_output=True, text=True, timeout=600)
    timing["compiled"] += time.monotonic() - t
    same = (a.stdout, a.returncode) == (b.stdout, b.returncode)
    verdict = (a.stdout.strip().splitlines() or ["(no output)"])[-1][:60]
    print(("same " if same else "DIFF ") + f"{label}: {verdict} (exit {a.returncode})")
    records.append({"case": label, "command": command[0], "identical": same, "exit": [a.returncode, b.returncode],
                    "interpreted_stdout_sha256": __import__("hashlib").sha256(a.stdout.encode()).hexdigest(),
                    "compiled_stdout_sha256": __import__("hashlib").sha256(b.stdout.encode()).hexdigest(),
                    "output_lines": len(a.stdout.splitlines())})
    if not same:
        failures.append(label)
kinds = {r["command"] for r in records}
exits = {r["exit"][0] for r in records}
coverage_ok = {"invocation", "borrow-exits", "dispatch-summary"} <= kinds and {0, 1, 2} <= exits and \
    any(r["command"] == "admit-report" for r in records)
(opts.results / "differential.json").write_text(json.dumps({
    "reference": reference.receipt(), "identity_controls": identity_controls, "cases": records, "seconds": {k: round(v, 1) for k, v in timing.items()}},
    indent=1, sort_keys=True))
print("%d/%d cases byte-identical (interpreted %.0f s, compiled %.0f s); coverage: commands %s, exits %s%s" % (
    len(records) - len(failures), len(records), timing["interpreted"], timing["compiled"], sorted(kinds),
    sorted(exits), "" if coverage_ok else " -- COVERAGE INCOMPLETE"))
sys.exit(1 if failures or not coverage_ok or not all(ok for _, ok in identity_controls) else 0)
