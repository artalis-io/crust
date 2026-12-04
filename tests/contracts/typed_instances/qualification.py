"""D3a qualification: typed records inside allocator-instance allocations.

Consumer-independent synthetic fixtures over two independent synthetic allocator
interfaces (`pool`: descriptor first, 16-byte declared alignment, copies preserve
the instance; `arena`: descriptor last, 8-byte declared alignment, copies
designate nothing). Nothing here is production evidence. For each fixture:

  * the configured driver verdict (source correspondence, native kernel, Lean);
  * for verified fixtures, the value returned on the successful path, derived
    by Lean from the executed graph and by a native AddressSanitizer build of the
    unchanged source with allocators that align to the declared guarantee and
    check every release's instance and size; every acquisition-failure schedule
    must also return without leaking;
  * the declared alignment premise in the receipt's trust inventory;
  * internally consistent graph corruptions that both engines accept but that
    disagree with the source or the declared contract: source correspondence
    must refuse every one.
Rejected fixtures must be rejected with the expected code, and unsupported ones
refused with the expected reason.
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
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from functools import cache  # noqa: E402
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout  # noqa: E402

interfaces = json.loads((here / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}

# name: (interface, descriptor formals, expected value | code | reason, alignment override)
VERIFIED = {"pool_mixed": ("pool", 1, 3), "pool_pointer": ("pool", 1, 1), "pool_siblings": ("pool", 1, 9),
            "pool_reacquire": ("pool", 1, 4), "two_pools": ("pool", 2, 2),
            "arena_mixed": ("arena", 1, 6), "arena_pointer": ("arena", 1, 0)}
REJECTED = {"uninitialized_read": ("pool", 1, "CR008"), "read_after_release": ("pool", 1, "CR001"),
            "stale_reacquire": ("pool", 1, "CR008"), "wrong_instance": ("pool", 2, "CR006"),
            "wrong_size": ("pool", 1, "CR008"), "short_extent": ("pool", 1, "CR008"),
            "no_alignment": ("pool", 1, "CR008"), "weak_alignment": ("pool", 1, "CR008")}
NATIVE_DEFECT = {"read_after_release": "sanitizer", "wrong_instance": "release mismatch", "wrong_size": "release mismatch"}
UNSUPPORTED = {"two_records": ("pool", 1, "one configured record per invocation")}
ALIGNMENT = {"no_alignment": None, "weak_alignment": 4}
# (fixture, description, replacements): consistent for both engines, wrong for the source or contract.
MUTATIONS = [
    ("pool_siblings", "same-typed sibling substituted in a load",
     [("load_member 3 0 1 int 32 32", "load_member 3 0 0 int 32 0")]),
    ("pool_pointer", "pointer representation flipped", [("nonnull @", "null @")]),
    ("pool_mixed", "alignment premise strengthened beyond the declared contract",
     [("allocator_alignment 0 16", "allocator_alignment 0 32")]),
    ("pool_mixed", "member alignment claim changed", [("long:64:8:8", "long:64:8:4")]),
    ("pool_mixed", "captured extent and release size changed together",
     [("extent_literal 2 32", "extent_literal 2 40"), ("define_int 32 @", "define_int 40 @")]),
    ("two_pools", "acquiring and releasing instance changed together",
     [("allocator_require 0 0 @", "allocator_require 1 1 @"), ("try_alloc_sized 2 0 3", "try_alloc_sized 2 1 3"),
      ("release_sized 2 0 ", "release_sized 2 1 "), ("allocator_alignment 0 16", "allocator_alignment 1 16")]),
]

VALUE = """import ResourceCFG
open CRust.ResourceCFG
private def returned (source : String) : Option Int := do
  let p ← decodeFunctionGraph source
  let s := initialStore p
  let start : ExecutionPoint := ⟨0,0,s,AllocationHistory.entry s (fun _ => none),[],0⟩
  let first ← nextPoint p start 0
  let rec finish : Nat → ExecutionPoint → Option Int
    | 0, _ => none
    | fuel+1, q => do
      if let some (_,r) := evaluateReturnAt p q [] then return r.value.z
      -- Follow the path on which every acquisition succeeds (outcome 0),
      -- the schedule of the native value.
      let next :: _ ← allNextPoints p q | none
      finish fuel next
  finish (p.blocks.length+1) first
"""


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
                          "--contracts", path, "--lean", opts.lean, "-I", here / "include"],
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
                            "-fno-sanitize-recover=undefined", f"-I{here / 'include'}", folder / "main.c",
                            here / "fixtures" / (name + ".c"), here / "src/allocators.c", "-o", binary],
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
    tx = Translation(opts.clang, [source], [str(here / "include")], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps([normalize(r) for r in rows]).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t], records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)))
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
            row["alignment_premise"] = [r for r in receipt.get("requires", []) if "declared alignment guarantee" in r]
            values.append((name, graph, expected))
            ok = (receipt["status"] == "verified_with_trust" and receipt["witness"]["verdict"] == "accepted" and
                  row["native"] == {"value": expected, "leaks": 0, "schedules": 5} and len(row["alignment_premise"]) == 1)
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

    checks = Path(work) / "Values.lean"
    checks.write_text(VALUE + "".join(f"#guard returned {json.dumps(g)} = some {v}\n" for _, g, v in values))
    run = subprocess.run([opts.lean, checks], cwd=work, env=env, capture_output=True, text=True, timeout=600)
    report["lean_return_values"] = {n: v for n, _, v in values} if run.returncode == 0 else run.stdout[-1000:]
    print(f"{'ok  ' if run.returncode == 0 else 'FAIL'} Lean-derived return values equal native values")
    if run.returncode:
        failures.append("lean values")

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
    print("FAILED: " + ", ".join(failures) if failures else "All D3a typed-instance fixtures qualified.")
    raise SystemExit(1 if failures else 0)
