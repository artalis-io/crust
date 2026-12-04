"""D3b qualification: allocator-descriptor members of typed records.

Consumer-independent synthetic fixtures over the two synthetic allocator
interfaces of the D3a suite (`pool`, `arena`; tests/contracts/typed_instances).
A descriptor member references descriptor storage; reads of it are checked by
both engines, and the allocator operand they supply is compared with the source
by correspondence. Nothing here is production evidence. For each fixture:

  * the configured driver verdict (source correspondence, native kernel, Lean);
  * for verified fixtures, the native AddressSanitizer value over all
    acquisition-failure schedules with instance- and size-checking allocators,
    which must equal the expected value without leaks;
  * internally consistent graph corruptions that both engines accept but that
    disagree with the source: source correspondence must refuse every one.
Rejected fixtures must be rejected with the expected code (with native
confirmation where observable), and unsupported ones refused with the reason.
No Keel interface or alignment premise is involved.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "kernel", "driver", "lean", "modules", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
shared = root / "tests/contracts/typed_instances"
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from functools import cache  # noqa: E402
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}

# name: (interface, descriptor formals, expected value | code | reason)
VERIFIED = {"store_release": ("pool", 1, 1), "field_allocates": ("pool", 1, 2), "two_instances": ("pool", 2, 3),
            "copied_before_overwrite": ("pool", 2, 4), "copied_before_release": ("pool", 1, 5),
            "overwrite_restored": ("pool", 2, 6), "siblings": ("pool", 1, 7), "reacquire": ("pool", 1, 8),
            "arena_box": ("arena", 1, 9)}
REJECTED = {"uninitialized": ("pool", 1, "CR008"), "conditional": ("pool", 1, "CR008"),
            "overwrite_before_release": ("pool", 2, "CR006"), "after_destruction": ("pool", 1, "CR001"),
            "stale_reacquire": ("pool", 1, "CR008"), "wrong_member": ("pool", 2, "CR006")}
NATIVE_DEFECT = {"overwrite_before_release": "release mismatch", "wrong_member": "release mismatch",
                 "after_destruction": "sanitizer"}
UNSUPPORTED = {"null_member": ("pool", 1, "unsupported descriptor member operand"),
               "zero_member": ("pool", 1, "unsupported descriptor member operand"),
               "opaque_member": ("pool", 1, "unsupported descriptor member operand")}
ALIGNMENT = {}
# (fixture, description, replacements): consistent for both engines, wrong for the source.
MUTATIONS = [
    ("siblings", "same-typed descriptor member substituted in a read",
     [("load_descriptor 3 0 0 0 0", "load_descriptor 3 0 2 128 0")]),
    ("two_instances", "stored and subsequently used designation changed together",
     [("store_descriptor 2 0 0 0 1", "store_descriptor 2 0 0 0 0"), ("load_descriptor 4 0 0 0 1", "load_descriptor 4 0 0 0 0"),
      ("allocator_require 1 1 @10", "allocator_require 0 0 @10"), ("try_alloc_sized 5 1 6", "try_alloc_sized 5 0 6"),
      ("release_sized 5 1 10", "release_sized 5 0 10")]),
]



def contracts(work, name, interface, formals):
    rows = json.loads(json.dumps(interfaces[interface]))
    if name in ALIGNMENT:
        acquire, = [r for r in rows if r["effect"] == "allocator_acquire"]
        if ALIGNMENT[name] is None:
            acquire["parameter"].pop("alignment")
        else:
            acquire["parameter"]["alignment"] = ALIGNMENT[name]
    rows.append({"function": name, "linkage": "external", "effect": "scalar_function", "evidence": "definition",
                 "parameter": [{"allocator": i} for i in range(formals)]})
    path = Path(work) / (name + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def drive(work, name, interface, formals):
    path, _ = contracts(work, name, interface, formals)
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (name + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, "-I", here / "include", "-I", shared / "include"],
                         capture_output=True, text=True, timeout=3600)
    return json.loads(run.stdout)


def native(work, name, interface, formals):
    folder = Path(tempfile.mkdtemp(dir=work))
    if interface == "pool":
        decl = f"int {name}({', '.join(['PoolAllocator *'] * formals)});"
        call = f"{name}({', '.join(['&first', '&second'][:formals])})"
    else:
        decl, call = f"int {name}(ArenaHandle *);", f"{name}(&arena)"
    (folder / "main.c").write_text(
        '#include <stdio.h>\n#include "pool.h"\n#include "arena.h"\n' + decl +
        "\nvoid ti_fail_acquisition(int);\nint ti_outstanding(void);\n"
        "int main(void) {\n  PoolAllocator first = {1}, second = {2};\n  ArenaHandle arena = {3};\n"
        "  (void)first; (void)second; (void)arena;\n"
        f"  for (int k = -1; k < 4; k++) {{ ti_fail_acquisition(k); int r = {call};\n"
        '    printf("%d %d\\n", r, ti_outstanding()); }\n  return 0;\n}\n')
    binary = folder / name
    build = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", f"-I{here / 'include'}", f"-I{shared / 'include'}", folder / "main.c",
                            here / "fixtures" / (name + ".c"), shared / "src/allocators.c", "-o", binary],
                           capture_output=True, text=True)
    if build.returncode:
        return "uncompilable"
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60)
    if "ERROR: AddressSanitizer" in run.stderr:
        return "sanitizer"
    if "release mismatch" in run.stderr:
        return "release mismatch"
    if run.returncode:
        return "failed"
    rows = [tuple(map(int, line.split())) for line in run.stdout.split("\n") if line]
    return {"value": rows[0][0], "leaks": sum(r[1] for r in rows), "schedules": len(rows)}


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def correspond(work, name, interface, formals, graph):
    source = here / "fixtures" / (name + ".c")
    _, rows = contracts(work, name, interface, formals)
    tx = Translation(opts.clang, [source], [str(here / "include"), str(shared / "include")], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps([normalize(r) for r in rows]).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)))
        except (ValueError, KeyError, IndexError) as error:
            return "refused: " + str(error)[:120]
        return "accepted"
    finally:
        tx.close()


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, values, graphs = {}, [], [], {}
    for name, (interface, formals, expected) in {**VERIFIED, **REJECTED, **UNSUPPORTED}.items():
        receipt = drive(work, name, interface, formals)
        row = {"interface": interface, "driver": receipt["status"]}
        if name in VERIFIED:
            graph = receipt["lowering"]["ir"]
            graphs[name] = graph
            row["native"] = native(work, name, interface, formals)
            ok = (receipt["status"] == "verified_with_trust" and receipt["witness"]["verdict"] == "accepted" and
                  row["native"] == {"value": expected, "leaks": 0, "schedules": 5})
            (opts.results / (name + ".receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        elif name in REJECTED:
            row["reason"] = receipt.get("reason", "")[:200]
            ok = receipt["status"] == "rejected" and row["reason"].startswith(expected)
            if name in NATIVE_DEFECT:
                row["native"] = native(work, name, interface, formals)
                ok = ok and row["native"] == NATIVE_DEFECT[name]
        else:
            row["reason"] = receipt.get("reason", "")[:300]
            ok = receipt["status"] == "unsupported" and expected in row["reason"]
        row["qualified"] = bool(ok)
        report[name] = row
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {json.dumps(row)[:400]}")
        if not ok:
            failures.append(name)

    report["mutations"] = {}
    for name, what, replacements in MUTATIONS:
        graph = graphs[name]
        for before, after in replacements:
            assert before in graph, (name, before)
            graph = graph.replace(before, after)
        kernel, lean = engines(work, graph)
        interface, formals, _ = VERIFIED[name]
        corr = correspond(work, name, interface, formals, graph)
        ok = kernel == "accepted" and lean == "accepted" and corr.startswith("refused")
        report["mutations"][f"{name}: {what}"] = {"kernel": kernel, "lean": lean, "correspondence": corr}
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {what}: kernel {kernel}, Lean {lean}, correspondence {corr}")
        if not ok:
            failures.append(f"mutation {name}: {what}")

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else "All D3b descriptor-member fixtures qualified.")
    raise SystemExit(1 if failures else 0)
