"""D3c qualification: ownership-bearing members of typed records.

Consumer-independent synthetic fixtures over the two synthetic allocator
interfaces of the D3a suite (`pool`, `arena`; tests/contracts/typed_instances).
An owned member is represented only by its child owner slot; acquisition into
it, installation, extraction, null assignment and release through it are
judged by both engines and compared with the source by correspondence. Nothing
here is production evidence. For each fixture:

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
VERIFIED = {"acquire_release": ("pool", 1, 1), "two_children": ("pool", 2, 2), "install_local": ("pool", 1, 3),
            "extract": ("pool", 1, 4), "through_member": ("pool", 1, 5), "null_members": ("pool", 1, 6),
            "reacquire": ("pool", 1, 7), "arena_crate": ("arena", 1, 8)}
REJECTED = {"overwrite_live": ("pool", 1, "CR002"), "double_release": ("pool", 1, "CR001"),
            "outstanding_child": ("pool", 1, "CR003"), "wrong_instance": ("pool", 2, "CR006"),
            "wrong_extent": ("pool", 1, "CR008"), "descriptor_overwrite": ("pool", 2, "CR006"),
            "after_record_release": ("pool", 1, "CR001"), "after_child_release": ("pool", 1, "CR001"),
            "stale_reacquire": ("pool", 1, "CR001"), "extracted_leak": ("pool", 1, "CR004"),
            "null_release": ("pool", 1, "CR001"), "local_after_install": ("pool", 1, "CR001")}
# Observable native consequence of each rejected defect, where the harness can see one.
NATIVE_DEFECT = {"overwrite_live": "leak", "double_release": "abort", "outstanding_child": "leak",
                 "wrong_instance": "release mismatch", "wrong_extent": "release mismatch",
                 "descriptor_overwrite": "release mismatch", "after_record_release": "sanitizer",
                 "extracted_leak": "leak"}
UNSUPPORTED = {"opaque_member": ("pool", 1, "unsupported owned member operand"),
               "sibling_move": ("pool", 1, "unsupported owned member operand")}
ALIGNMENT = {}
# (fixture, description, replacements): consistent for both engines, wrong for the source.
MUTATIONS = [
    ("two_children", "same-typed sibling members exchanged in the acquisition destinations",
     [("owned_field 4 0 2\nowned_field 6 0 3", "owned_field 4 0 3\nowned_field 6 0 2"),
      ("field 2 0 2 @10", "field 2 0 3 @10"), ("field 2 0 3 @15", "field 2 0 2 @15")]),
    ("install_local", "installation removed and the release redirected to the local",
     [("move 3 5 @14", "define_int 0 @14"), ("release_sized 5 0 10 1", "release_sized 3 0 10 1")]),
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
    if run.returncode < 0:
        return "abort"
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
                observed = "leak" if isinstance(row["native"], dict) and row["native"]["leaks"] else row["native"]
                ok = ok and observed == NATIVE_DEFECT[name]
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
    print("FAILED: " + ", ".join(failures) if failures else "All D3c owned-member fixtures qualified.")
    raise SystemExit(1 if failures else 0)
