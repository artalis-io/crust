"""Borrowed-receiver provider qualification (source level).

Consumer-independent synthetic fixtures over the two synthetic allocator
interfaces of the D3a suite (`pool`, `arena`; tests/contracts/typed_instances)
and the containers of the consumed-record suite. Each provider is lent one live
container record through a pointer to its first member, with the same entry
premises as a consumed-record provider except E3: the caller keeps ownership.
Every return must give the record back in its entry lifetime with the entry
invariant re-established; a shared receiver admits reads only. Nothing here is
production evidence. For each fixture and receiver mode:

  * both routes: the Python/Lean reference (`verified_with_trust`, Lean replay
    accepted) and the native route (`native_verified`), with identical graphs,
    trusted premises, guarantees and correspondence records, or the same refusal;
  * for verified fixtures, native AddressSanitizer runs that build the record as
    a factory would (child live, and null where the entry admits it), call the
    provider through the base pointer, and check what the caller observes: the
    record and child still live and still releasable with their captured sizes,
    the descriptor and extent members unchanged, and for a shared receiver every
    byte of the record unchanged;
  * contract substitutions on unchanged sources;
  * internally consistent graph corruptions (and contract-and-graph corruptions)
    that both engines accept but that disagree with the source or the contract:
    both correspondence checkers (Python and native) must refuse each, with
    identical traces.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "kernel", "driver", "crust", "lean", "modules", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
shared = root / "tests/contracts/typed_instances"
containers_include = root / "tests/contracts/consumed_records/include"
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
INCLUDES = [containers_include, shared / "include"]

POOL = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
            nullable=True, extent="cap")
ARENA = dict(container="arena_buf", first_member="base", alignment=8, descriptor="arena", owned="payload",
             nullable=True, extent="cap")

# (fixture, mode): (interface, entry, expected status, expected reason fragment)
CASES = {
    # Read-only preservation.
    ("pool_on_complete", "shared"): ("pool", POOL, "verified", None),
    ("pool_unused", "shared"): ("pool", POOL, "verified", None),
    ("pool_peek", "shared"): ("pool", POOL, "verified", None),
    ("arena_on_complete", "shared"): ("arena", ARENA, "verified", None),
    ("pool_on_complete", "exclusive"): ("pool", POOL, "verified", None),
    # Authorized mutable operations.
    ("pool_reset", "exclusive"): ("pool", POOL, "verified", None),
    ("pool_clear_child", "exclusive"): ("pool", POOL, "verified", None),
    # Unauthorized mutation through a shared receiver.
    ("pool_reset", "shared"): ("pool", POOL, "unsupported", "operation outside a shared receiver's permission"),
    ("pool_clear_child", "shared"): ("pool", POOL, "unsupported", "operation outside a shared receiver's permission"),
    # Receiver release (on every path, or on one of two returns): outside an exclusive
    # receiver's authority, refused at the operation, not only at the return.
    ("pool_release_record", "exclusive"): ("pool", POOL, "unsupported", "operation outside an exclusive receiver's authority"),
    ("pool_one_return", "exclusive"): ("pool", POOL, "unsupported", "operation outside an exclusive receiver's authority"),
    # Child release without restoration; invalidated extent relation: the exit invariant.
    ("pool_release_child", "exclusive"): ("pool", POOL, "rejected", "CR007"),
    ("pool_cap_overwritten", "exclusive"): ("pool", POOL, "rejected", "CR008"),
    # Releasing the child where the entry excludes a null child: outside the authority.
    ("pool_clear_child", "exclusive-live"): ("pool", dict(POOL, nullable=False), "unsupported", "operation outside an exclusive receiver's authority"),
    # Outside the admitted source subset: refused before any verdict.
    ("pool_len_read", "shared"): ("pool", POOL, "unsupported", "unsupported scalar condition operands"),
    ("pool_descriptor_swap", "exclusive"): ("pool", POOL, "unsupported", "unsupported descriptor member operand"),
    ("pool_descriptor_null", "exclusive"): ("pool", POOL, "unsupported", "unsupported descriptor member operand"),
    ("pool_escape", "shared"): ("pool", POOL, "unsupported", "unsupported destination place"),
    ("pool_child_escape", "shared"): ("pool", POOL, "unsupported", "unsupported destination place"),
    ("pool_acquire", "exclusive"): ("pool", POOL, "unsupported", "admits no acquisition"),
    # Incorrect receiver identity: the contract names another container than the body downcasts to.
    ("pool_reset", "exclusive-arena"): ("pool", ARENA, "unsupported", ""),
}

# (fixture, mode, description, graph replacements, contract change): consistent for both engines,
# wrong for the source or the contract. Each must be refused by both correspondence checkers.
MUTATIONS = [
    ("pool_on_complete", "shared", "receiver mode widened to exclusive in the graph",
     [("receiver shared", "receiver exclusive")], None),
    ("pool_on_complete", "shared", "nullable child premise narrowed to a live child",
     [("entry_child 3 3 nullable", "entry_child 3 3 live")], None),
    ("pool_on_complete", "shared", "entry alignment premise strengthened",
     [("entry_record 1 0 2 8", "entry_record 1 0 2 16")], None),
    ("pool_reset", "exclusive", "the source's member store dropped from the graph", ["DROP_STORE"], None),
    ("pool_reset", "exclusive", "contract and graph both claim a shared receiver; the store dropped",
     ["DROP_STORE", ("receiver exclusive", "receiver shared")], "shared"),
    ("pool_reset", "exclusive", "the stored value changed (b->len = 7)", [("define_int 0 ", "define_int 7 ")], None),
]


def mode_of(mode):
    return mode.split("-")[0]


def contracts(work, name, interface, spec, mode, suffix=""):
    rows = json.loads(json.dumps(interfaces[interface]))
    rows.append({"function": name, "linkage": "external", "evidence": "definition",
                 "permissions": [{"parameter": 0, "permission": mode_of(mode)}], "effects": [],
                 "result": {"void": True}, "entry": spec})
    path = Path(work) / f"{name}.{mode}{suffix}.json"
    path.write_text(json.dumps(rows))
    return path, rows


def include_args():
    return sum((["-I", str(i)] for i in INCLUDES), [])


def reference(work, name, interface, spec, mode):
    path, _ = contracts(work, name, interface, spec, mode)
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (name + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, *include_args()],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native_route(work, name, interface, spec, mode):
    path, _ = contracts(work, name, interface, spec, mode)
    run = subprocess.run([opts.crust, "verify", "--function", name, "--contracts", path, *include_args(),
                          here / "fixtures" / (name + ".c")], capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def execute(work, name, interface, mode, nullable):
    """Native corroboration of what the caller observes after the call."""
    folder = Path(tempfile.mkdtemp(dir=work))
    if interface == "pool":
        build = ("  PoolAllocator pool = {1};\n  PoolBuf *b = pool_alloc(&pool, sizeof(PoolBuf));\n"
                 "  b->alloc = &pool; b->len = 5; b->cap = 32;\n  b->data = live ? pool_alloc(&pool, 32) : NULL;\n")
        alloc, data, kind, put = "alloc", "data", "PoolBuf", ("pool_free(b->alloc, b->data, b->cap)",
                                                              "pool_free(&pool, b, sizeof(PoolBuf))")
    else:
        build = ("  ArenaHandle arena = {3};\n  struct arena_buf *b = arena_get(sizeof(struct arena_buf), &arena);\n"
                 "  b->arena = &arena; b->used = 0; b->cap = 32;\n  b->payload = live ? arena_get(32, &arena) : NULL;\n")
        alloc, data, kind, put = "arena", "payload", "struct arena_buf", (
            "arena_put(b->payload, b->cap, b->arena)", "arena_put(b, sizeof(struct arena_buf), &arena)")
    exclusive = mode_of(mode) == "exclusive"
    (folder / "main.c").write_text(
        '#include <stdio.h>\n#include <string.h>\n#include "containers.h"\n' +
        f"void {name}(struct vbase *);\nint ti_outstanding(void);\n"
        "static int run(int live) {\n" + build +
        f"  {kind} before;\n  memcpy(&before, b, sizeof before);\n  {name}(&b->base);\n"
        f"  if (b->{alloc} != before.{alloc}) return 100;\n"
        + ("" if exclusive else "  if (memcmp(&before, b, sizeof before)) return 101;\n") +
        f"  if (b->{data} && (b->{data} != before.{data} || b->cap != before.cap)) return 102;\n"
        f"  if (b->{data}) {put[0]};\n  {put[1]};\n  return ti_outstanding();\n}}\n"
        "int main(void) {\n  int r = run(1);\n" + ("  r += run(0);\n" if nullable else "") +
        '  printf("%d\\n", r);\n  return 0;\n}\n')
    binary = folder / name
    built = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", *[f"-I{i}" for i in INCLUDES],
                            folder / "main.c", here / "fixtures" / (name + ".c"), shared / "src/allocators.c",
                            "-o", binary], capture_output=True, text=True)
    if built.returncode:
        return "uncompilable: " + built.stderr[-200:]
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60)
    if "ERROR: AddressSanitizer" in run.stderr or "runtime error" in run.stderr:
        return "sanitizer"
    if "release mismatch" in run.stderr:
        return "release mismatch"
    if run.returncode:
        return f"failed {run.returncode}"
    value = int(run.stdout.split()[0])
    return {"caller_observation": "intact", "entry_states": 2 if nullable else 1} if value == 0 else f"observed {value}"


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def python_trace(work, name, rows, graph, parse_rows=None):
    """The Python checker's trace. The source is parsed under `parse_rows` (the source's own
    contract) when given: as the native checker, which parses without contract-driven lowering,
    correspondence then judges the graph against the corrupted contract `rows`."""
    source = here / "fixtures" / (name + ".c")
    rows = [normalize(r) for r in rows]
    parse_rows = [normalize(r) for r in parse_rows] if parse_rows else rows
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [], scoped_admission=True)
    trace = {}
    try:
        try:
            ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(parse_rows).encode(),
                              literal_array_bounds=True, layout_operands=True, resource_operands=True)
        except ValueError as error:
            return {"admission": admission_reason(str(error))}
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a),
                  trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def admission_reason(text):
    """The CR diagnostic of an admission refusal, without paths."""
    return next((line.split("error: ", 1)[1] for line in text.splitlines() if "error: " in line), text[-200:])


def native_trace(work, name, rows_path, graph):
    g = Path(work) / "mutated.ir"
    g.write_text(graph)
    run = subprocess.run([opts.crust, "correspond", "--function", name, "--contracts", rows_path, "--graph", g,
                          *include_args(), here / "fixtures" / (name + ".c")], capture_output=True, text=True,
                         timeout=900)
    try:
        out = json.loads(run.stdout)
    except ValueError:
        return {"error": run.stderr[-300:]}
    if "trace" in out:
        return out["trace"]
    return {"admission": admission_reason(out.get("reason") or "")}


def mutate(graph, replacements):
    lines = graph.splitlines(keepends=True)
    for r in replacements:
        if r == "DROP_STORE":
            keep = [x for x in lines if "store_member" not in x]
            assert len(keep) < len(lines)
            # the scalar defining the stored value goes too
            lines = [x for x in keep if "define_int" not in x]
        elif r == "DROP_RELEASE":
            drop = [x for x in lines if "release_sized" in x]
            assert drop
            lines = [x for x in lines if "release_sized" not in x]
        else:
            before, after = r
            text = "".join(lines)
            assert before in text, before
            lines = text.replace(before, after).splitlines(keepends=True)
    return "".join(lines)


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, graphs = {}, [], {}
    for (name, mode), (interface, spec, expected, reason) in CASES.items():
        label = f"{name} ({mode})"
        p, n = reference(work, name, interface, spec, mode), native_route(work, name, interface, spec, mode)
        row = {"python": p.get("status"), "native": n.get("status"),
               "reason": (p.get("reason") or "")[:240], "native_reason": (n.get("reason") or "")[:240]}
        lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
        if expected == "verified":
            graphs[(name, mode)] = p["lowering"]["ir"]
            row["lean"] = lean
            row["identical"] = {k: p.get(a) == n.get(b) for k, a, b in (
                ("graph", "lowering", "lowering"), ("premises", "requires", "trusted_premises"),
                ("ensures", "ensures", "ensures"), ("correspondence", "source_correspondence", "source_correspondence"))}
            row["identical"]["graph"] = (p.get("lowering") or {}).get("ir") == (n.get("lowering") or {}).get("ir")
            row["execution"] = execute(work, name, interface, mode, spec["nullable"])
            ok = (p.get("status") == "verified_with_trust" and lean == "accepted" and
                  n.get("status") == "native_verified" and all(row["identical"].values()) and
                  row["execution"] == {"caller_observation": "intact", "entry_states": 2 if spec["nullable"] else 1})
            (opts.results / f"{name}.{mode}.receipt.json").write_text(json.dumps(p, indent=2, sort_keys=True) + "\n")
        else:
            same = (p.get("reason") or "").split("error: ")[-1].split("\n")[0] == \
                   (n.get("reason") or "").split("error: ")[-1].split("\n")[0]
            ok = p.get("status") == n.get("status") == expected and reason in (p.get("reason") or "") and same
            row["same_refusal"] = same
        row["qualified"] = bool(ok)
        report[label] = row
        print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(row)[:420]}")
        if not ok:
            failures.append(label)

    report["mutations"] = {}
    for name, mode, what, replacements, contract_mode in MUTATIONS:
        graph = mutate(graphs[(name, mode)], replacements)
        kernel, lean = engines(work, graph)
        interface, spec, _, _ = CASES[(name, mode)]
        rows_path, rows = contracts(work, name, interface, spec, contract_mode or mode)
        _, own_rows = contracts(work, name, interface, spec, mode, ".source")
        py = python_trace(work, name, rows, graph, own_rows if contract_mode else None)
        na = native_trace(work, name, rows_path, graph)
        same = all(py.get(k) == na.get(k) for k in ("needs", "refused", "result", "binding", "paths", "admission"))
        refused = py.get("refused") or (py.get("admission") and "admission: " + py["admission"])
        ok = kernel == "accepted" and lean == "accepted" and bool(refused) and same
        report["mutations"][f"{name} ({mode}): {what}"] = {"kernel": kernel, "lean": lean, "python": refused,
                                                           "native": na.get("refused"), "identical_traces": same}
        print(f"{'ok  ' if ok else 'FAIL'} {name} ({mode}): {what}: kernel {kernel}, Lean {lean}, "
              f"correspondence {refused!r} (traces identical: {same})")
        if not ok:
            failures.append(f"mutation {name}: {what}")

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else
          f"All {len(CASES)} borrowed-receiver fixtures and {len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
