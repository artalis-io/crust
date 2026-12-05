"""Exported-record construction qualification (factory route).

Synthetic factories over the two synthetic allocator interfaces of the D3a suite
(`pool`, `arena`; tests/contracts/typed_instances). Each factory checks its
descriptor with a declared validity query, acquires a typed record whose first
member is a callback table, derives a bounded capacity from a converted opaque
input, stores static function designators, acquires the owned buffer with that
capacity, and either cleans up and returns NULL or returns the first member.
Nothing here is production evidence. For each fixture:

  * the configured driver verdict (source correspondence, native kernel, Lean);
  * for verified fixtures, native AddressSanitizer runs over every acquisition
    failure schedule and several converted inputs. A successful result is then
    destroyed as a consumed-record provider would destroy it (data released with
    `cap`, the record with its size, both through the stored descriptor); the
    size- and instance-checking allocators confirm the exit premises natively;
  * internally consistent graph corruptions that both engines accept but that
    disagree with the source or contract: source correspondence must refuse each.

Rejected fixtures must be rejected with the expected code (with native
confirmation where observable) and unsupported ones refused with the reason.
Native execution confirms behaviour only; it never establishes a premise.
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

POOL = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
            descriptor="alloc", owned="data", extent="cap")
FIXED = dict(POOL, discarded=[1, 2], input=-1)
ARENA = dict(allocator=0, discarded=[], input=1, container="arena_buf", first_member="base", alignment=8,
             descriptor="arena", owned="bytes", extent="size")
QUERY = {"pool": "pool_valid", "arena": "arena_valid"}
# name: (interface, contract, expected code | reason)
VERIFIED = {"pool_factory": ("pool", POOL, None), "arena_factory": ("arena", ARENA, None),
            "pool_fixed": ("pool", FIXED, None)}
REJECTED = {"leak_partial": ("pool", POOL, "CR004"), "wrong_cleanup_size": ("pool", POOL, "CR008"),
            "unchecked_limit": ("pool", POOL, "CR008"), "zero_capacity": ("pool", POOL, "CR008"),
            "cap_from_limit": ("pool", POOL, "CR008"), "cap_constant": ("pool", POOL, "CR008"),
            "reassigned_size": ("pool", POOL, "CR008"), "cap_before_data": ("pool", POOL, "CR008"),
            "descriptor_unset": ("pool", POOL, "CR006"), "child_extracted": ("pool", POOL, "CR007"),
            "null_after_success": ("pool", POOL, "CR004")}
# Observable native consequence of each rejected defect (pool factory harness).
NATIVE_DEFECT = {"leak_partial": "leak", "wrong_cleanup_size": "release mismatch",
                 "cap_from_limit": "invariant", "cap_constant": "release mismatch",
                 "reassigned_size": "release mismatch", "null_after_success": "leak"}
UNSUPPORTED = {"convert_discarded": ("pool", POOL, "unsupported converted input"),
               "null_callback": ("pool", POOL, "unsupported function member store"),
               "capacity_read": ("pool", POOL, ""),
               "no_validity_check": ("pool", POOL, "acquisition not preceded by the declared descriptor query"),
               "validity_voided": ("pool", POOL, "acquisition not preceded by the declared descriptor query")}
# Contract substitutions and alignment controls on unchanged correct factories.
# name: (fixture, interface, contract, acquire alignment (None: drop), expected status, reason fragment)
SUBSTITUTED = {
    "extent member substituted in the contract": ("pool_factory", "pool", dict(POOL, extent="max_size"), 16,
                                                  "rejected", "CR008"),
    "owned member substituted in the contract": ("pool_factory", "pool", dict(POOL, owned="alloc"), 16,
                                                 "unsupported", ""),
    "exit alignment above the declared guarantee": ("arena_factory", "arena", dict(ARENA, alignment=16), 8,
                                                    "rejected", "CR008"),
    "no declared alignment guarantee": ("pool_factory", "pool", POOL, None, "rejected", "CR008"),
}
# (fixture, description, replacements): consistent for both engines, wrong for the source or contract.
MUTATIONS = [
    ("pool_factory", "callback addresses exchanged between the members",
     [("store_function 1 0 0 0 0", "store_function 1 0 0 0 1"), ("store_function 1 0 1 64 1", "store_function 1 0 1 64 0")]),
    ("pool_factory", "capacity comparison weakened to >=", [("compare_branch gt v:5 v:3", "compare_branch ge v:5 v:3")]),
    ("pool_factory", "validity query removed", [("query 0 @", "edges 2\n  # @")]),
    ("pool_factory", "extent member moved with its exit premise to max_size",
     [("exit_child 7 5", "exit_child 7 6"), ("owned_extent 7 0 5", "owned_extent 7 0 6"),
      ("store_value 1 0 5 320 5", "store_value 1 0 5 320 3"), ("store_value 1 0 6 384 3", "store_value 1 0 6 384 5")]),
]


def contracts(work, name, interface, spec, alignment=16):
    rows = json.loads(json.dumps(interfaces[interface]))
    acquire, = [r for r in rows if r["effect"] == "allocator_acquire"]
    if alignment is None:
        acquire["parameter"].pop("alignment", None)
    else:
        acquire["parameter"]["alignment"] = alignment
    rows.append({"function": QUERY[interface], "linkage": "internal", "effect": "descriptor_query",
                 "evidence": "definition", "parameter": {"descriptor": 0}})
    rows.append({"function": name, "linkage": "external", "effect": "exported_record", "evidence": "definition",
                 "parameter": spec})
    path = Path(work) / (name + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def default_alignment(interface):
    return 16 if interface == "pool" else 8


def drive(work, name, interface, spec, alignment="default"):
    alignment = default_alignment(interface) if alignment == "default" else alignment
    path, _ = contracts(work, name, interface, spec, alignment)
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (name + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, "-I", here / "include", "-I", shared / "include"],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native(work, name, interface, spec):
    folder = Path(tempfile.mkdtemp(dir=work))
    if interface == "pool":
        call = f"{name}(&pool, 0, (void *)(size_t)limit)" if spec["input"] >= 0 else f"{name}(&pool, 0, 0)"
        decl = f"struct vbase *{name}(PoolAllocator *, const void *, void *);"
        destroy = ("    PoolBuf *b = (PoolBuf *)r;\n    if (!b->data || !b->cap || b->len) return 90;\n"
                   "    pool_free(b->alloc, b->data, b->cap);\n    pool_free(b->alloc, b, sizeof(PoolBuf));\n")
    else:
        call = f"{name}(&arena, (void *)(size_t)limit)"
        decl = f"struct vbase *{name}(ArenaHandle *, void *);"
        destroy = ("    struct arena_buf *b = (struct arena_buf *)r;\n    if (!b->bytes || !b->size) return 90;\n"
                   "    arena_put(b->bytes, b->size, b->arena);\n    arena_put(b, sizeof(struct arena_buf), b->arena);\n")
    (folder / "main.c").write_text(
        '#include <stdio.h>\n#include "factories.h"\n' + decl +
        "\nvoid ti_fail_acquisition(int);\nint ti_outstanding(void);\n"
        "static int run(int valid, int fail, size_t limit, int *built) {\n"
        "  PoolAllocator pool = {valid}; ArenaHandle arena = {valid};\n  (void)pool; (void)arena;\n"
        "  ti_fail_acquisition(fail);\n"
        f"  struct vbase *r = {call};\n"
        "  if (r) {\n    ++*built;\n" + destroy + "  }\n  return ti_outstanding();\n}\n"
        "int main(void) {\n  size_t limits[] = {0, 1, 31, 32, 63, 64, 255, 256, 4096};\n  int leaks = 0, built = 0, runs = 0;\n"
        "  for (int valid = 0; valid < 2; valid++) for (int fail = -1; fail < 2; fail++)\n"
        "    for (int i = 0; i < 9; i++) { int k = run(valid, fail, limits[i], &built); if (k >= 90) return k; leaks += k; runs++; }\n"
        '  printf("%d %d %d\\n", leaks, built, runs);\n  return 0;\n}\n')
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
        return "failed" if run.returncode != 90 else "invariant"
    leaks, built, runs = map(int, run.stdout.split())
    return "leak" if leaks else {"leaks": 0, "constructed": built, "runs": runs}


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def correspond(work, name, interface, spec, graph):
    source = here / "fixtures" / (name + ".c")
    _, rows = contracts(work, name, interface, spec, default_alignment(interface))
    rows = [normalize(r) for r in rows]
    tx = Translation(opts.clang, [source], [str(here / "include"), str(shared / "include")], [], [], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(rows).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a))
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
        receipt = drive(work, name, interface, spec)
        row = {"interface": interface, "driver": receipt["status"]}
        if kind == "verified":
            graphs[name] = receipt.get("lowering", {}).get("ir", "")
            row["native"] = native(work, name, interface, spec)
            ok = (receipt["status"] == "verified_with_trust" and receipt["witness"]["verdict"] == "accepted" and
                  isinstance(row["native"], dict) and row["native"]["constructed"] > 0)
            if not ok:
                row["reason"] = receipt.get("reason", "")[:300]
            (opts.results / (name + ".receipt.json")).write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        elif kind == "rejected":
            row["reason"] = receipt.get("reason", "")[:200]
            ok = receipt["status"] == "rejected" and row["reason"].startswith(expected)
            if name in NATIVE_DEFECT:
                row["native"] = native(work, name, interface, spec)
                ok = ok and row["native"] == NATIVE_DEFECT[name]
        else:
            row["reason"] = receipt.get("reason", "")[:300]
            ok = receipt["status"] == "unsupported" and expected in row["reason"]
        row["qualified"] = bool(ok)
        report[name] = row
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {json.dumps(row)[:400]}")
        if not ok:
            failures.append(name)

    for what, (name, interface, spec, alignment, status, fragment) in SUBSTITUTED.items():
        receipt = drive(work, name, interface, spec, alignment)
        reason = receipt.get("reason", "")
        ok = receipt["status"] == status and reason.startswith(fragment)
        report[what] = {"driver": receipt["status"], "reason": reason[:200], "qualified": ok}
        print(f"{'ok  ' if ok else 'FAIL'} {what}: {receipt['status']}: {reason[:160]}")
        if not ok:
            failures.append(what)

    report["mutations"] = {}
    for name, what, replacements in MUTATIONS:
        graph = graphs.get(name, "")
        try:
            for before, after in replacements:
                assert before in graph, (name, before)
                graph = graph.replace(before, after)
            graph = "\n".join(line for line in graph.split("\n") if not line.lstrip().startswith("#"))
        except AssertionError as missing:
            print(f"FAIL {name}: {what}: graph lacks {missing}")
            failures.append(f"mutation {name}: {what}")
            continue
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
    print("FAILED: " + ", ".join(failures) if failures else "All exported-record construction fixtures qualified.")
    raise SystemExit(1 if failures else 0)
