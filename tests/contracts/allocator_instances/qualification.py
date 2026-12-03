"""Qualify declaration-bound allocator instances on an actual C allocator interface.

For every fixture this records four independent observations:
  * the configured driver verdict (correspondence, native kernel, Lean replay);
  * a separate lowering of the same source whose graph is replayed by Lean on
    its own, so rejected graphs are also checked for native/Lean agreement;
  * a native run of the caller against the production dispatch functions and
    a tracking allocator under every acquisition failure schedule;
  * for the accepted caller, graph mutations that source correspondence must refuse.

A rejection counts as semantic detection only when the driver reports
"rejected" (the verification engine), which happens after source
correspondence has accepted the lowering. Frontend refusals are "unsupported".
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("driver", "lean", "results", "clang", "audit", "kernel", "interface"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--suite", required=True, help="suite JSON beside this script")
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
sys.path.insert(0, str(root / "src/contracts"))
sys.path.insert(0, str(root / "src/admission"))
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check as correspond  # noqa: E402
from schema import Violation  # noqa: E402
from lean_model import model_directory  # noqa: E402

suite = json.loads((here / opts.suite).read_text())
includes = [str(opts.interface / p) for p in suite["include"]]
dispatch = [str(opts.interface / p) for p in suite["dispatch"]]
opts.results.mkdir(parents=True, exist_ok=True)


def overlay(work, fixture):
    rows = json.loads((here / suite["contracts"]).read_text())
    rows.append({"function": fixture["function"], "linkage": "external", "effect": "scalar_function",
                 "evidence": "definition", "parameter": [{"allocator": i} for i in range(fixture["arity"])]})
    path = Path(work) / (fixture["function"] + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def lower(source, function, rows):
    tx = Translation(opts.clang, [source], includes, [], [], defines=[], target=None, flags=[], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, opts.audit, [function], function_contracts=json.dumps([normalize(r) for r in rows]).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        return ast, tx.lowered[function]["ir"], tx.files[str(source)]
    finally:
        tx.close()


def lean_verdict(model, graph):
    path = Path(WORK) / "graph.ir"
    path.write_text(graph)
    run = subprocess.run([opts.lean, "--run", Path(WORK) / "Run.lean", "invocation", path], cwd=WORK,
                         env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(model)},
                         capture_output=True, text=True, timeout=120)
    return run.stdout.strip() or "error"


def native(source, fixture):
    binary = Path(tempfile.mkdtemp(dir=WORK)) / fixture["function"]
    flags = [f"-DENTRY={fixture['function']}", f"-DARITY={fixture['arity']}", "-D" + suite["interface"]]
    if fixture.get("distinct_callbacks"):
        flags.append("-DDISTINCT_CALLBACKS")
    if fixture.get("aliased"):
        flags.append("-DALIASED")
    subprocess.run([opts.clang, "-std=c11", "-g", "-O1", "-fsanitize=address,undefined",
                    "-fno-sanitize-recover=undefined", *flags, *[f"-I{i}" for i in includes],
                    str(here / "harness.c"), str(source), *dispatch, "-o", str(binary)], check=True)
    # A fixture marked deliberate_leak releases wrongly by design, so its
    # allocation stays outstanding; the harness's own trackers report that
    # violation. LeakSanitizer (on by default with AddressSanitizer on Linux) would
    # end such a process at exit without flushing the report, so only these
    # fixtures run without it. Accept fixtures always run with leak detection.
    env = dict(os.environ)
    if fixture.get("deliberate_leak"):
        if fixture["expect"] == "accept":
            raise SystemExit(f"{fixture['function']}: an accepted fixture cannot be a deliberate leak")
        env["ASAN_OPTIONS"] = ":".join(filter(None, [os.environ.get("ASAN_OPTIONS"), "detect_leaks=0"]))
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60, env=env)
    kinds = sorted({line.split("violation: ", 1)[1] for line in run.stdout.splitlines() if "violation: " in line})
    return {"clean": run.returncode == 0, "summary": run.stdout.splitlines()[-1], "violations": kinds}


def mutations(ast, source, function, graph, rows, digest):
    """Coordinated graph changes that keep the graph well formed must still fail correspondence."""
    lines = graph.splitlines()
    releases = [i for i, l in enumerate(lines) if l.split()[:1] == ["release_sized"]]
    copies = [i for i, l in enumerate(lines) if l.split()[:1] == ["allocator_copy"]]
    variants = {}
    if len(releases) >= 2:
        a, b = releases[-2], releases[-1]
        wa, wb = lines[a].split(), lines[b].split()
        swapped = list(lines)
        swapped[a] = " ".join(["  release_sized", wb[1], *wa[2:]])
        swapped[b] = " ".join(["  release_sized", wa[1], *wb[2:]])
        variants["swapped_release_bases"] = swapped
        redirected = list(lines)
        redirected[b] = " ".join(["  release_sized", wb[1], wa[2], *wb[3:]])
        variants["redirected_release_descriptor"] = redirected
    sizes = [i for i, l in enumerate(lines) if l.split()[:1] == ["define_int"] and i + 2 in releases]
    if sizes:
        changed = list(lines)
        w = changed[sizes[0]].split()
        changed[sizes[0]] = f"  define_int {int(w[1]) * 2} {w[2]}"
        variants["changed_release_size"] = changed
    if copies:
        dropped = list(lines)
        w = dropped[copies[0]].split()
        dropped[copies[0]] = f"  allocator_invalidate {w[2]} {w[3]}"
        variants["copy_replaced_by_write"] = dropped
    outcome = {}
    for name, text in variants.items():
        try:
            correspond(ast, source, source.read_bytes(), function, "\n".join(text) + "\n", rows, digest)
        except (Violation, ValueError, KeyError, IndexError):
            outcome[name] = "refused"
        else:
            outcome[name] = "ACCEPTED"
    return outcome


with tempfile.TemporaryDirectory() as work:
    WORK = work
    formal = root / "formal/lean"
    model = model_directory(opts.lean, ("ResourceCFG",), scratch=work, formal=formal).path
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report = {"interface": suite["interface"], "model_sha256": hashlib.sha256((formal / "ResourceCFG.lean").read_bytes()).hexdigest(),
              "fixtures": {}}
    failures = []
    for fixture in suite["fixtures"]:
        source = (here / fixture["source"]).resolve()
        path, rows = overlay(work, fixture)
        cmd = [opts.driver, "--source", source, "--admit-function", fixture["function"], "--contracts", path,
               "--lean", opts.lean, *[a for i in includes for a in ("-I", i)]]
        process = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)
        receipt = json.loads(process.stdout)
        row = {"expected": fixture["expect"], "driver": receipt["status"]}
        if receipt["status"] != "verified_with_trust":
            row["reason"] = receipt.get("reason")
        ast, graph, digest = lower(source, fixture["function"], rows)
        row["graph_sha256"] = hashlib.sha256(graph.encode()).hexdigest()
        kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
        row["kernel"] = "accepted" if kernel.returncode == 0 else kernel.stderr.split()[0] if kernel.stderr else "error"
        row["lean"] = lean_verdict(model, graph)
        row["native"] = native(source, fixture)
        if fixture["expect"] == "accept":
            ok = (receipt["status"] == "verified_with_trust" and row["kernel"] == "accepted" and
                  row["lean"] == "accepted" and row["native"]["clean"])
            row["mutations"] = mutations(ast, source, fixture["function"], graph, rows, digest)
            ok = ok and all(v == "refused" for v in row["mutations"].values())
            (opts.results / (fixture["function"] + ".receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        else:
            ok = (receipt["status"] == "rejected" and process.returncode == 1 and
                  receipt["reason"].startswith(fixture["expect"]) and row["kernel"] == fixture["expect"] and
                  row["lean"] == "rejected" and not row["native"]["clean"])
        row["qualified"] = ok
        if not ok:
            failures.append(fixture["function"])
        report["fixtures"][fixture["function"]] = row
        print(fixture["function"], json.dumps({k: v for k, v in row.items() if k != "graph_sha256"}))
    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else "All fixtures qualified.")
    raise SystemExit(1 if failures else 0)
