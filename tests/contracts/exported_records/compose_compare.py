"""Per-exit comparison of native and Lean checked provider composition.

The native kernel (`crust-ir --compose`) and the Lean runner (`composeExitsReport`,
the `compose-exits` command) print one canonical JSON line per distinct producer
outcome, then the verdict. Each line holds:

- the exit kind and the producer's actual exit state;
- whether the transport was accepted or refused;
- the transported consumer state;
- the consumer's outcome from that state.

The representation names slots, not allocation identities, and gives extent
evidence as the Lean reference records it. Native-only diagnostics sit under
`native` keys, which are not compared.

Justified differences that the representation removes:

- Allocation identities: native incarnation numbers versus Lean
  `AllocationName`s. Both are named by the slot that holds them.
- The name supply (`nextIncarnation` versus `next`) and Lean's `contentEpoch`:
  not printed.
- Evidence through scalar locals: the native acquisition-origin record is
  reported under `native`. The compared evidence is Lean's (none).
- Exploration order and duplicate paths: lines are compared as sets.
"""
import json
import subprocess
from pathlib import Path

LEAN_BATCH = r'''import ResourceCFG
open CRust.ResourceCFG
#eval show IO Unit from do
  let pairs := (← IO.FS.readFile "pairs.txt").splitOn "\n" |>.filter (!·.isEmpty)
  let out ← IO.FS.Handle.mk "reports.txt" .write
  for line in pairs do
    match line.splitOn "\t" with
    | [id, a, b] =>
      let lines := match decodeFunctionGraph (← IO.FS.readFile a), decodeFunctionGraph (← IO.FS.readFile b) with
        | some f, some c =>
          if f.pointerResult && consumerProfile c && exitMatchesEntry f c then composeExitsReport f c
          else ["{\"verdict\":\"unsupported\"}"]
        | _, _ => ["{\"verdict\":\"unsupported\"}"]
      for l in lines do out.putStrLn (id ++ "\t" ++ l)
    | _ => pure ()
'''


def strip(value):
    if isinstance(value, dict):
        return {k: strip(v) for k, v in value.items() if k != "native"}
    if isinstance(value, list):
        return [strip(v) for v in value]
    return value


def normalise(lines):
    """(set of exit lines, producer status, verdict) from report lines."""
    exits, producer, verdict = set(), "accepted", None
    for line in lines:
        if not line.strip():
            continue
        row = strip(json.loads(line))
        if "verdict" in row:
            verdict = row["verdict"]
        elif "producer" in row and "exit" not in row:
            producer = row["producer"]
        else:
            exits.add(json.dumps(row, sort_keys=True))
    return exits, producer, verdict


def native(kernel, producer, consumer):
    run = subprocess.run([kernel, "--compose", producer, consumer], capture_output=True, text=True, timeout=600)
    return run.stdout.splitlines(), run.returncode, run.stderr.strip()


def lean_batch(lean, modules, work, pairs):
    """pairs: [(id, producer_path, consumer_path)] -> {id: [lines]} in one Lean process."""
    work = Path(work)
    (work / "Batch.lean").write_text(LEAN_BATCH)
    (work / "pairs.txt").write_text("".join(f"{i}\t{a}\t{b}\n" for i, a, b in pairs))
    run = subprocess.run([lean, "Batch.lean"], cwd=work, capture_output=True, text=True, timeout=36000,
                         env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(modules)})
    if run.returncode != 0:
        raise SystemExit("Lean composition batch failed: " + (run.stderr or run.stdout)[-2000:])
    reports = {i: [] for i, _, _ in pairs}
    for line in (work / "reports.txt").read_text().splitlines():
        i, text = line.split("\t", 1)
        reports[i].append(text)
    return reports


def compare(native_lines, lean_lines):
    """None when native and Lean agree at every level, else a description."""
    n_exits, n_producer, n_verdict = normalise(native_lines)
    l_exits, l_producer, l_verdict = normalise(lean_lines)
    problems = []
    if n_verdict != l_verdict:
        problems.append(f"verdict native {n_verdict} / Lean {l_verdict}")
    # A pair outside the profile: Lean refuses it before analysis (no producer
    # line), native may refuse it in its producer analysis (CR9xx).
    if n_verdict == l_verdict == "unsupported":
        return None
    if n_producer != l_producer:
        problems.append(f"producer native {n_producer} / Lean {l_producer}")
    if n_producer == l_producer == "accepted" and n_exits != l_exits:
        only_n, only_l = sorted(n_exits - l_exits), sorted(l_exits - n_exits)
        problems.append(f"{len(only_n)} exit lines only native, {len(only_l)} only Lean; "
                        f"first native {only_n[:1]} first Lean {only_l[:1]}")
    return "; ".join(problems) or None
