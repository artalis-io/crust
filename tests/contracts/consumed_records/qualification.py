"""Consumed-record provider qualification (entry premises E1-E7).

Consumer-independent synthetic fixtures over the two synthetic allocator
interfaces of the D3a suite (`pool`, `arena`; tests/contracts/typed_instances).
Each provider receives one live container record through a pointer to its first
member and must discharge the record and its nullable owned child. Nothing here
is production evidence. For each fixture:

  * the configured driver verdict (source correspondence, native kernel, Lean);
  * for verified fixtures, native AddressSanitizer runs of a harness that builds
    the record as a factory would (child live, and child null where the contract
    allows it), calls the provider through the base pointer and requires every
    allocation released with matching instance and size;
  * internally consistent graph corruptions that both engines accept but that
    disagree with the source or the contract: correspondence must refuse each.

Rejected fixtures violate the provider body under its contract; they must be
rejected with the expected code, with native confirmation where observable.
Unsupported fixtures violate the entry contract's shape (container, first
member, alignment, members); they must be refused before any verdict. Native
execution never establishes an entry premise.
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
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}

POOL = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
            nullable=True, extent="cap")
ARENA = dict(container="arena_buf", first_member="base", alignment=8, descriptor="arena", owned="payload",
             nullable=True, extent="cap")
# name: (interface, entry contract, expected value | code | reason)
VERIFIED = {"pool_destroy": ("pool", POOL, None), "pool_destroy_live": ("pool", dict(POOL, nullable=False), None),
            "arena_destroy": ("arena", ARENA, None)}
REJECTED = {"wrong_size_member": ("pool", POOL, "CR008"), "record_first": ("pool", POOL, "CR003"),
            "double_release": ("pool", POOL, "CR001"), "missing_child": ("pool", POOL, "CR003"),
            "leaked_record": ("pool", POOL, "CR004"), "cap_overwritten": ("pool", POOL, "CR008"),
            "unguarded_null": ("pool", POOL, "CR001"), "wrong_record_size": ("pool", POOL, "CR008")}
# Observable native consequence of each rejected body defect (child live unless noted).
NATIVE_DEFECT = {"wrong_size_member": "release mismatch", "record_first": "sanitizer", "double_release": "abort",
                 "missing_child": "leak", "leaked_record": "leak", "cap_overwritten": "release mismatch",
                 "wrong_record_size": "release mismatch"}
UNSUPPORTED = {
    "misplaced_base": ("pool", dict(POOL, container="Misplaced"), "not the container's first member"),
    "foreign_base": ("pool", dict(POOL, container="Foreign"), "not the container's first member"),
    "pool_destroy": ("pool", dict(POOL, alignment=4), "entry alignment below the container's alignment"),
    "receiver_reused": ("pool", POOL, ""),
    "base_accessed": ("pool", POOL, ""),
}
# Contract-substitution controls on an unchanged correct provider.
# name: (fixture, interface, contract, expected driver status)
SUBSTITUTED = {"extent member substituted in the contract": ("pool_destroy", "pool", dict(POOL, extent="len"), "rejected"),
               "owned member substituted in the contract": ("pool_destroy", "pool", dict(POOL, owned="alloc"), "unsupported")}
# (fixture, description, replacements): consistent for both engines, wrong for the source or contract.
MUTATIONS = [
    ("pool_destroy", "nullable child premise narrowed to a live child", [("entry_child 3 3 nullable", "entry_child 3 3 live")]),
    ("pool_destroy", "entry alignment premise strengthened", [("entry_record 1 0 2 8", "entry_record 1 0 2 16")]),
    ("pool_destroy", "extent premise and release size moved together to the length member",
     [("entry_child 3 3 nullable", "entry_child 3 2 nullable"),
      ("release_sized 3 0 member 0 3 ulong 64 320", "release_sized 3 0 member 0 2 ulong 64 256")]),
]


def contracts(work, name, interface, spec):
    rows = json.loads(json.dumps(interfaces[interface]))
    rows.append({"function": name, "linkage": "external", "evidence": "definition",
                 "permissions": [{"parameter": 0, "permission": "owned"}], "effects": [{"consume": 0}],
                 "result": {"void": True}, "entry": spec})
    path = Path(work) / (name + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def drive(work, name, interface, spec):
    path, _ = contracts(work, name, interface, spec)
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (name + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, "-I", here / "include", "-I", shared / "include"],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native(work, name, interface, nullable=True):
    folder = Path(tempfile.mkdtemp(dir=work))
    if interface == "pool":
        build = ("  PoolAllocator pool = {1};\n  PoolBuf *b = pool_alloc(&pool, sizeof(PoolBuf));\n"
                 "  b->alloc = &pool; b->len = 0; b->cap = 32;\n  b->data = live ? pool_alloc(&pool, 32) : NULL;\n")
    else:
        build = ("  ArenaHandle arena = {3};\n  struct arena_buf *b = arena_get(sizeof(struct arena_buf), &arena);\n"
                 "  b->arena = &arena; b->used = 0; b->cap = 32;\n  b->payload = live ? arena_get(32, &arena) : NULL;\n")
    (folder / "main.c").write_text(
        '#include <stdio.h>\n#include "containers.h"\n' + f"void {name}(struct vbase *);\nint ti_outstanding(void);\n"
        "static int run(int live) {\n" + build + f"  {name}(&b->base);\n  return ti_outstanding();\n}}\n"
        "int main(void) {\n  int leaks = run(1);\n" + ("  leaks += run(0);\n" if nullable else "") +
        '  printf("%d\\n", leaks);\n  return 0;\n}\n')
    binary = folder / name
    build = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", f"-I{here / 'include'}", f"-I{shared / 'include'}",
                            folder / "main.c", here / "fixtures" / (name + ".c"), shared / "src/allocators.c",
                            "-o", binary], capture_output=True, text=True)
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
    leaks = int(run.stdout.split()[0])
    return "leak" if leaks else {"leaks": 0, "entry_states": 2 if nullable else 1}


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def correspond(work, name, interface, spec, graph):
    source = here / "fixtures" / (name + ".c")
    _, rows = contracts(work, name, interface, spec)
    rows = [normalize(r) for r in rows]
    tx = Translation(opts.clang, [source], [str(here / "include"), str(shared / "include")], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(rows).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o: container_layout(tx, source, r, n, d, o))
        except (ValueError, KeyError, IndexError, TypeError) as error:
            return "refused: " + str(error)[:120]
        return "accepted"
    finally:
        tx.close()


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, graphs = {}, [], {}
    runs = [(n, v, "verified") for n, v in VERIFIED.items()] + [(n, v, "rejected") for n, v in REJECTED.items()] + \
           [(n, v, "unsupported") for n, v in UNSUPPORTED.items()]
    for name, (interface, spec, expected), kind in runs:
        label = name if kind != "unsupported" or name not in VERIFIED else name + " (alignment 4)"
        receipt = drive(work, name, interface, spec)
        row = {"interface": interface, "driver": receipt["status"]}
        if kind == "verified":
            graphs[name] = receipt["lowering"]["ir"]
            row["native"] = native(work, name, interface, spec["nullable"])
            ok = (receipt["status"] == "verified_with_trust" and receipt["witness"]["verdict"] == "accepted" and
                  row["native"] == {"leaks": 0, "entry_states": 2 if spec["nullable"] else 1})
            (opts.results / (name + ".receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        elif kind == "rejected":
            row["reason"] = receipt.get("reason", "")[:200]
            ok = receipt["status"] == "rejected" and row["reason"].startswith(expected)
            if name in NATIVE_DEFECT:
                row["native"] = native(work, name, interface, nullable=False)
                ok = ok and row["native"] == NATIVE_DEFECT[name]
        else:
            row["reason"] = receipt.get("reason", "")[:300]
            ok = receipt["status"] == "unsupported" and expected in row["reason"]
        row["qualified"] = bool(ok)
        report[label] = row
        print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(row)[:400]}")
        if not ok:
            failures.append(label)

    for what, (name, interface, spec, status) in SUBSTITUTED.items():
        receipt = drive(work, name, interface, spec)
        ok = receipt["status"] == status
        report[what] = {"driver": receipt["status"], "reason": receipt.get("reason", "")[:200], "qualified": ok}
        print(f"{'ok  ' if ok else 'FAIL'} {what}: {receipt['status']}: {receipt.get('reason', '')[:160]}")
        if not ok:
            failures.append(what)

    report["mutations"] = {}
    for name, what, replacements in MUTATIONS:
        graph = graphs[name]
        for before, after in replacements:
            assert before in graph, (name, before)
            graph = graph.replace(before, after)
        kernel, lean = engines(work, graph)
        interface, spec, _ = VERIFIED[name]
        corr = correspond(work, name, interface, spec, graph)
        ok = kernel == "accepted" and lean == "accepted" and corr.startswith("refused")
        report["mutations"][f"{name}: {what}"] = {"kernel": kernel, "lean": lean, "correspondence": corr}
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {what}: kernel {kernel}, Lean {lean}, correspondence {corr}")
        if not ok:
            failures.append(f"mutation {name}: {what}")

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else "All consumed-record provider fixtures qualified.")
    raise SystemExit(1 if failures else 0)
