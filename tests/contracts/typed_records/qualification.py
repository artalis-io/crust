"""D1 qualification: mixed integer and data-pointer record members.

Consumer-independent synthetic fixtures; no production project is involved, and
nothing here is production evidence. For each fixture this records:

  * the configured driver verdict (source correspondence, native kernel, Lean replay);
  * for verified fixtures, the value returned on the successful allocation path,
    derived independently twice: by Lean from the executed graph, and by a native
    AddressSanitizer build of the unchanged source; both must equal the expected
    value, and the kernel's dump of the graph must round-trip;
  * graph changes that the kernel and Lean still accept, but that alter which
    member, which representation or which layout the graph claims. Source
    correspondence must refuse every one: it is the only stage that can.
Rejected fixtures must be rejected by the driver with the expected code;
unsupported ones must be refused with the expected reason.
"""
import argparse
import json
import os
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
from translation import Translation  # noqa: E402
from typed_memory_correspondence import check  # noqa: E402

fixtures = here / "fixtures"
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}

VERIFIED = {"out_of_order": 2, "partial": 5, "nullable_null": 0, "nullable_set": 1, "overwrite": 1,
            "siblings": 9, "unsigned_member": 4}
REJECTED = {"uninitialized_read": "CR008", "uninitialized_pointer": "CR008", "read_after_free": "CR001"}
UNSUPPORTED = {
    "self_pointer": "unsupported pointer member operand",          # a pointer into a tracked resource
    "local_static": "expected plain initialized automatic declaration",
    "callback_member": "unsupported integer record member",       # function pointer member
    "char_member": "unsupported integer record member",
    "pointer_compare": "unsupported scalar initializer",          # only `member != NULL` is admitted
    "unsigned_wrap": "unsupported converted assignment operand",  # a negative operand never reaches a store
}
# (fixture, description, original text, replacement): accepted by both engines,
# refused by correspondence.
MUTATIONS = [
    ("siblings", "same-typed sibling substituted in a load", "load_member 3 0 1 int 32 32", "load_member 3 0 0 int 32 0"),
    ("nullable_set", "pointer representation flipped", "nonnull @", "null @"),
    ("nullable_null", "same-typed pointer member substituted in store and test",
     ("store_pointer 1 0 3 192", "test_pointer 3 0 3 192"), ("store_pointer 1 0 2 128", "test_pointer 3 0 2 128")),
    ("out_of_order", "member alignment claim changed", "long:64:8:8", "long:64:8:4"),
    ("out_of_order", "allocator alignment premise strengthened", "allocator_alignment 0 8", "allocator_alignment 0 16"),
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
      let [next] ← allNextPoints p q | none
      finish fuel next
  finish (p.blocks.length+1) first
"""


def overlay(work, name):
    path = Path(work) / (name + ".json")
    path.write_text(json.dumps([dict(function=name, linkage="external", effect="scalar_function",
                                     parameter=[], evidence="definition")]))
    return path


def drive(work, name):
    run = subprocess.run([opts.driver, "--source", fixtures / (name + ".c"), "--admit-function", name,
                          "--contracts", overlay(work, name), "--lean", opts.lean, "-I", fixtures],
                         capture_output=True, text=True, timeout=3600)
    return json.loads(run.stdout)


def native(work, name):
    folder = Path(tempfile.mkdtemp(dir=work))
    (folder / "main.c").write_text(f'#include <stdio.h>\nint {name}(void);\n'
                                   f'int main(void) {{ printf("%d\\n", {name}()); return 0; }}\n')
    binary = folder / name
    build = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", f"-I{fixtures}", folder / "main.c",
                            fixtures / (name + ".c"), "-o", binary], capture_output=True, text=True)
    if build.returncode:
        return "uncompilable"
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60)
    if "ERROR: AddressSanitizer" in run.stderr:
        return "sanitizer"
    return int(run.stdout) if run.returncode == 0 else "failed"


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def correspond(name, graph):
    source = fixtures / (name + ".c")
    row = dict(function=name, linkage="external", effect="scalar_function", parameter=[], evidence="definition")
    tx = Translation(opts.clang, [source], [str(fixtures)], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, opts.audit, [name], resource_operands=True, layout_operands=True,
                          function_contracts=json.dumps([row]).encode())
        try:
            check(tx, ast, source, name, graph)
        except (ValueError, KeyError, IndexError) as error:
            return "refused: " + str(error)[:120]
        return "accepted"
    finally:
        tx.close()


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, values, graphs = {}, [], [], {}
    for name in [*VERIFIED, *REJECTED, *UNSUPPORTED]:
        receipt = drive(work, name)
        row = {"driver": receipt["status"]}
        if name in VERIFIED:
            graph = receipt["lowering"]["ir"]
            graphs[name] = graph
            dumped = subprocess.run([opts.kernel, "--dump"], input=graph, capture_output=True, text=True).stdout
            row.update(native=native(work, name), dump_round_trip=dumped == graph,
                       trusted=sorted(receipt.get("requires", [])))
            values.append((name, graph, VERIFIED[name]))
            ok = (receipt["status"] == "verified_with_trust" and receipt["witness"]["verdict"] == "accepted" and
                  row["native"] == VERIFIED[name] and row["dump_round_trip"])
            (opts.results / (name + ".receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        elif name in REJECTED:
            row["reason"] = receipt.get("reason", "")[:200]
            ok = receipt["status"] == "rejected" and row["reason"].startswith(REJECTED[name])
            if name == "read_after_free":
                row["native"] = native(work, name)
                ok = ok and row["native"] == "sanitizer"
        else:
            row["reason"] = receipt.get("reason", "")[:300]
            ok = receipt["status"] == "unsupported" and UNSUPPORTED[name] in row["reason"]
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
    for name, what, before, after in MUTATIONS:
        graph = graphs[name]
        for b, a in zip(*(before, after) if isinstance(before, tuple) else ((before,), (after,))):
            assert b in graph, (name, b)
            graph = graph.replace(b, a)
        kernel, lean = engines(work, graph)
        corr = correspond(name, graph)
        ok = corr.startswith("refused")
        report["mutations"][f"{name}: {what}"] = {"kernel": kernel, "lean": lean, "correspondence": corr}
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {what}: kernel {kernel}, Lean {lean}, correspondence {corr}")
        if not ok:
            failures.append(f"mutation {name}: {what}")

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else "All D1 typed-record fixtures qualified.")
    raise SystemExit(1 if failures else 0)
