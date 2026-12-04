"""Qualify `sizeof(T)` as an allocation extent on a synthetic allocator interface.

Independent of every production project. For each fixture this records:
  * the configured driver verdict (source correspondence, native kernel, Lean replay);
  * for accepted fixtures, the extents the correspondence confirmed through a
    separate Clang compilation, compared with the expected layout table for this
    host and with sizeof evaluated by a natively compiled program;
  * the literal twin: the same source with each sizeof(T) replaced by its
    confirmed value must lower to a byte-identical graph, so the kernel and Lean
    consume the extent exactly as they consume an equal literal;
  * coordinated graph changes to the extents, which correspondence must refuse;
  * for rejected fixtures, the kernel and Lean verdicts on the separately lowered graph;
  * a native run under AddressSanitizer with a size-checking tracker and every
    acquisition failure schedule.
Finally the accepted fixtures are submitted for foreign targets, which the driver
must refuse rather than evaluate.

These are synthetic qualification fixtures, not production evidence.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("driver", "lean", "results", "clang", "audit", "kernel"):
    cli.add_argument("--" + flag, required=True, type=Path)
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

suite = json.loads((here / "suite.json").read_text())
include = here / suite["include"]
dispatch = here / suite["dispatch"]
host = f"{platform.system()}-{platform.machine()}"
opts.results.mkdir(parents=True, exist_ok=True)


def contracts(work, function):
    rows = json.loads((here / suite["interface"]).read_text())
    rows.append({"function": function, "linkage": "external", "effect": "scalar_function",
                 "evidence": "definition", "parameter": [{"allocator": 0}]})
    path = Path(work) / (function + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def drive(source, function, path, extra=()):
    run = subprocess.run([opts.driver, "--source", source, "--admit-function", function, "--contracts", path,
                          "--lean", opts.lean, "-I", include, *extra], capture_output=True, text=True, timeout=3600)
    return json.loads(run.stdout), run.returncode


def translation(source):
    return Translation(opts.clang, [source], [str(include)], [], [], defines=[], target=None, flags=[],
                       scoped_admission=True)


def lower(source, function, rows):
    tx = translation(source)
    try:
        ast, _ = tx.parse(source, opts.audit, [function], function_contracts=json.dumps([normalize(r) for r in rows]).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        return ast, tx.lowered[function]["ir"], tx.files[str(source)]
    finally:
        tx.close()


def sizes_of(source):
    def sizes(name):
        tx = translation(source)
        try:
            return tx.type_sizes(source, [name])[name]
        finally:
            tx.close()
    return sizes


def lean_verdict(model, graph):
    path = Path(WORK) / "graph.ir"
    path.write_text(graph)
    run = subprocess.run([opts.lean, "--run", Path(WORK) / "Run.lean", "invocation", path], cwd=WORK,
                         env={"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(model)},
                         capture_output=True, text=True, timeout=120)
    return run.stdout.strip() or "error"


def native(source, function, intentional_leak):
    binary = Path(tempfile.mkdtemp(dir=WORK)) / function
    build = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", f"-DENTRY={function}", f"-I{include}",
                            str(here / "harness.c"), str(source), str(dispatch), "-o", str(binary)],
                           capture_output=True, text=True)
    if build.returncode:
        return "uncompilable"
    # A fixture designated intentional_leak in suite.json leaves its allocation
    # outstanding on purpose, and the tracker reports that. LeakSanitizer (default
    # on Linux) would end the process at exit first, so only those fixtures run
    # without it. Every other fixture keeps it, and AddressSanitizer errors are
    # reported for all fixtures.
    env = dict(os.environ)
    if intentional_leak:
        env["ASAN_OPTIONS"] = ":".join(filter(None, [os.environ.get("ASAN_OPTIONS"), "detect_leaks=0"]))
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60, env=env)
    if "ERROR: AddressSanitizer" in run.stderr:
        return "sanitizer"
    return "clean" if run.returncode == 0 else "violation"


def native_sizes(source, names):
    """sizeof(T) as evaluated by a natively compiled program that includes the fixture."""
    probe = Path(tempfile.mkdtemp(dir=WORK))
    (probe / "probe.c").write_text(f'#include <stdio.h>\n#include "{source}"\nint main(void) {{\n' +
                                   "".join(f'    printf("%zu\\n", sizeof({n}));\n' for n in names) + "    return 0;\n}\n")
    subprocess.run([opts.clang, "-std=c11", f"-I{include}", str(probe / "probe.c"), str(dispatch), "-o", str(probe / "probe")],
                   check=True)
    values = subprocess.run([probe / "probe"], capture_output=True, text=True, check=True).stdout.split()
    return dict(zip(names, map(int, values)))


def twin(source, extents):
    text = source.read_text()
    for name, value in extents.items():
        text = text.replace(f"sizeof({name})", str(value))
    path = Path(tempfile.mkdtemp(dir=WORK)) / source.name
    path.write_text(text)
    return path


def mutations(ast, source, function, graph, rows, digest):
    lines = graph.splitlines()
    variants = {}
    for i, line in enumerate(lines):
        words = line.split()
        if words[:1] == ["extent_literal"]:
            changed = list(lines)
            changed[i] = f"extent_literal {words[1]} {int(words[2]) + 8}"
            variants[f"acquire_extent_{words[1]}_plus_8"] = changed
    for i, line in enumerate(lines):
        words = line.split()
        if words[:1] == ["define_int"] and any(l.split()[:1] == ["release_sized"] for l in lines[i + 1:i + 3]):
            changed = list(lines)
            changed[i] = f"  define_int {int(words[1]) - 1} {words[2]}"
            variants[f"release_size_line_{i}_minus_1"] = changed
    outcome = {}
    for name, text in variants.items():
        try:
            correspond(ast, source, source.read_bytes(), function, "\n".join(text) + "\n", rows, digest,
                       sizes=sizes_of(source))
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
    report = {"host": host, "model_sha256": hashlib.sha256((formal / "ResourceCFG.lean").read_bytes()).hexdigest(),
              "evidence": "synthetic qualification fixtures; not production evidence", "fixtures": {}}
    failures = []
    for fixture in suite["fixtures"]:
        function = fixture["function"]
        source = (here / "fixtures" / (function + ".c")).resolve()
        path, rows = contracts(work, function)
        receipt, code = drive(source, function, path)
        row = {"expected": fixture["expect"], "driver": receipt["status"]}
        if receipt["status"] != "verified_with_trust":
            row["reason"] = receipt.get("reason", "")[:300]
        row["native"] = native(source, function, fixture.get("intentional_leak", False))
        if fixture["expect"] == "accept":
            expected = fixture["extents"].get(host)
            confirmed = receipt.get("source_correspondence", {}).get("sizeof_extents", {})
            row["sizeof_extents"] = confirmed
            row["native_sizes"] = native_sizes(source, sorted(confirmed)) if confirmed else {}
            row["trusted_layout_facts"] = sorted(r for r in receipt.get("requires", []) if r.startswith("sizeof("))
            ast, graph, digest = lower(source, function, rows)
            twin_receipt, _ = drive(twin(source, confirmed), function, path)
            twin_graph = twin_receipt.get("source_correspondence", {}).get("graph_sha256")
            row["graph_sha256"] = hashlib.sha256(graph.encode()).hexdigest()
            row["literal_twin"] = {"status": twin_receipt["status"], "same_graph": twin_graph == row["graph_sha256"]}
            row["mutations"] = mutations(ast, source, function, graph, rows, digest)
            ok = (receipt["status"] == "verified_with_trust" and expected is not None and confirmed == expected and
                  row["native_sizes"] == expected and len(row["trusted_layout_facts"]) == len(expected))
            ok = (ok and row["literal_twin"] == {"status": "verified_with_trust", "same_graph": True} and
                  row["mutations"] and all(v == "refused" for v in row["mutations"].values()) and
                  row["native"] == "clean")
            if expected is None:
                row["note"] = f"no expected layout recorded for {host}"
            (opts.results / (function + ".receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        elif fixture["expect"] == "unsupported":
            ok = (receipt["status"] == "unsupported" and fixture["reason"] in receipt.get("reason", "") and
                  row["native"] == fixture["native"])
        else:
            ast, graph, digest = lower(source, function, rows)
            kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
            row["kernel"] = "accepted" if kernel.returncode == 0 else kernel.stderr.split()[0] if kernel.stderr else "error"
            row["lean"] = lean_verdict(model, graph)
            ok = (receipt["status"] == "rejected" and code == 1 and receipt["reason"].startswith(fixture["expect"]) and
                  row["kernel"] == fixture["expect"] and row["lean"] == "rejected" and row["native"] == fixture["native"])
        row["qualified"] = bool(ok)
        if not ok:
            failures.append(function)
        report["fixtures"][function] = row
        print(function, json.dumps({k: v for k, v in row.items() if k != "graph_sha256"}))
    native_arch = {"arm64": "aarch64"}.get(platform.machine(), platform.machine())
    report["foreign_targets"] = {}
    for target in suite["foreign_targets"]:
        if target.startswith(native_arch + "-") and platform.system().lower() in target:
            continue
        path, _ = contracts(work, "padding")
        receipt, _ = drive((here / "fixtures/padding.c").resolve(), "padding", path, ["--target=" + target])
        refused = receipt["status"] == "unsupported" and "native target" in receipt.get("reason", "")
        report["foreign_targets"][target] = receipt["status"]
        print("foreign target", target, receipt["status"])
        if not refused:
            failures.append("foreign:" + target)
    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else "All sizeof-extent fixtures qualified.")
    raise SystemExit(1 if failures else 0)
