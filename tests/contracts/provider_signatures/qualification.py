"""Provider signature qualification (M2a, source level).

A record provider (consumed or borrowed) may declare further formals after its
receiver, each a `size` (a `size_t`) or a `byte_source` (a pointer to const
bytes), and an `int` result. The formals bind nothing: no ownership,
initialization, accessible extent, non-aliasing or length is assumed of a byte
source, and a declared formal may only be discarded. The result is an integer
literal at every return. The receiver invariant is checked at every return,
independently of the value. Synthetic fixtures over the D3a `pool` interface;
nothing here is production evidence. For each case:

  * both routes (Python/Lean reference and native) with the same status and
    refusal; for a verified case, identical graphs, premises, guarantees and
    correspondence records, Lean replay accepted, and a native
    AddressSanitizer run checking what the caller observes and the result;
  * contract-form refusals (unjustified byte-region guarantees);
  * contract and graph corruptions that both engines accept, refused by both
    correspondence checkers (Python and native) with identical traces.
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
INCLUDES = [root / "tests/contracts/consumed_records/include", shared / "include"]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
POOL = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
            nullable=True, extent="cap")
BS = {"parameter": 1, "kind": "byte_source"}
SZ = {"parameter": 2, "kind": "size"}
BOTH = [BS, SZ]


def row(name, permission="shared", inputs=BOTH, result="scalar", entry=POOL, **override):
    r = {"function": name, "linkage": "external", "evidence": "definition",
         "permissions": [{"parameter": 0, "permission": permission}],
         "effects": [{"consume": 0}] if permission == "owned" else [], "result": {result: True}, "entry": entry}
    if inputs:
        r["inputs"] = inputs
    r.update(override)
    return r


# label: (fixture, contract row, expected status, reason fragment)
CASES = {
    # Positive.
    "byte source and size discarded; result 0": ("sig_discard", row("sig_discard"), "verified", None),
    "one size formal; void result": ("sig_size_only", row("sig_size_only", inputs=[{"parameter": 1, "kind": "size"}],
                                                          result="void"), "verified", None),
    "formals never mentioned; result -1": ("sig_unused", row("sig_unused"), "verified", None),
    "two returns, results 1 and 0": ("sig_two_results", row("sig_two_results"), "verified", None),
    "exclusive: child emptied, results 1 and 0": ("sig_clear_status", row("sig_clear_status", "exclusive"),
                                                  "verified", None),
    "consumed: everything released, result 0": ("sig_consumed_status", row("sig_consumed_status", "owned"),
                                                "verified", None),
    # The receiver invariant at every return, independently of the result.
    "exclusive: result 1 with the child released and the member dangling": (
        "sig_release_unrestored", row("sig_release_unrestored", "exclusive"), "rejected", "CR007"),
    # Authority unchanged.
    "exclusive: the lent record released": ("sig_release_record", row("sig_release_record", "exclusive"),
                                            "unsupported", "operation outside an exclusive receiver's authority"),
    "shared: a member store": ("sig_shared_store", row("sig_shared_store"), "unsupported",
                               "operation outside a shared receiver's permission"),
    # Declared formals bind nothing: any use other than a discard is refused.
    # Since M2c a size formal is a scalar operand of comparisons and checked arithmetic; tested as a
    # truth value it is still no admitted condition.
    "the size formal tested as a truth value": ("sig_size_used", row("sig_size_used"), "unsupported",
                                                "unsupported scalar condition operands"),
    "a read through the byte source": ("sig_bytes_read", row("sig_bytes_read"), "unsupported",
                                       "provider formal data outside its admitted use"),
    "the byte source released": ("sig_bytes_freed", row("sig_bytes_freed", "exclusive"), "unsupported",
                                 "provider formal data outside its admitted use"),
    "the byte source installed as the owned child": ("sig_bytes_installed", row("sig_bytes_installed", "exclusive"),
                                                     "unsupported", "provider formal data outside its admitted use"),
    # Results: integer literals only.
    "a non-literal result": ("sig_nonliteral", row("sig_nonliteral"), "unsupported",
                             "record provider returns only integer literals"),
    # The declaration against the contract: types, order, count, receiver, result.
    "size declared as int": ("sig_int_len", row("sig_int_len"), "unsupported",
                             "provider formal type differs from its contract"),
    "byte source not const": ("sig_mutable_bytes", row("sig_mutable_bytes"), "unsupported",
                              "provider formal type differs from its contract"),
    "formals in the other order": ("sig_swapped", row("sig_swapped"), "unsupported",
                                   "provider formal type differs from its contract"),
    "receiver not the first formal": ("sig_receiver_last", row("sig_receiver_last"), "unsupported",
                                      "consumed receiver is not an unqualified record pointer"),
    "an undeclared formal": ("sig_extra_formal", row("sig_extra_formal"), "unsupported",
                             "provider signature differs from its contract"),
    "a declared formal missing from the contract": ("sig_discard", row("sig_discard", inputs=[BS]), "unsupported",
                                                    "provider signature differs from its contract"),
    "an int function declared void": ("sig_discard", row("sig_discard", result="void"), "unsupported",
                                      "provider signature differs from its contract"),
    "a void function declared int": ("sig_size_only", row("sig_size_only", inputs=[{"parameter": 1, "kind": "size"}]),
                                     "unsupported", "provider signature differs from its contract"),
    # Unjustified byte-region guarantees in the contract: refused before any lowering.
    "a byte source declared readable for the size": (
        "sig_discard", row("sig_discard", inputs=[dict(BS, readable="len"), SZ]), "unsupported",
        "unsupported borrowed-receiver entry contract"),
    "a byte source declared as an owned region": (
        "sig_discard", row("sig_discard", inputs=[{"parameter": 1, "kind": "owned_bytes"}, SZ]), "unsupported",
        "unsupported borrowed-receiver entry contract"),
    "a byte source given a shared permission": (
        "sig_discard", row("sig_discard", permissions=[{"parameter": 0, "permission": "shared"},
                                                       {"parameter": 1, "permission": "shared"}]),
        "unsupported", "unsupported consumed-record entry contract"),
    "formals declared out of order": ("sig_discard", row("sig_discard", inputs=[SZ, BS]), "unsupported",
                                      "unsupported borrowed-receiver entry contract"),
}
# Existing one-formal void providers keep their M1 graphs exactly.
EXISTING = {"pool_on_complete": "shared", "pool_clear_child": "exclusive"}

# (label, verified case, graph replacements, contract changes): consistent for both engines, wrong for
# the source or the contract.
MUTATIONS = [
    ("a result changed in the graph", "two returns, results 1 and 0", [("return_int 1", "return_int 7")], None),
    ("a result changed in the graph (negative)", "formals never mentioned; result -1",
     [("return_int -1", "return_int 0")], None),
    ("a formal dropped from the graph", "byte source and size discarded; result 0",
     [("provider_input 2 size\n", "")], None),
    ("formal kinds swapped in the contract and the graph",
     "byte source and size discarded; result 0",
     [("provider_input 1 byte_source", "provider_input 1 SWAP"), ("provider_input 2 size", "provider_input 2 byte_source"),
      ("provider_input 1 SWAP", "provider_input 1 size")],
     dict(inputs=[{"parameter": 1, "kind": "size"}, {"parameter": 2, "kind": "byte_source"}])),
    ("a formal dropped from the contract and the graph", "byte source and size discarded; result 0",
     [("provider_input 2 size\n", "")], dict(inputs=[BS])),
    ("the int result declared void in the contract and the graph", "byte source and size discarded; result 0",
     [("scalar_function int 32", "scalar_function void 32"), ("return_int 0", "return")], dict(result={"void": True})),
]


def contracts(work, label, contract):
    rows = json.loads(json.dumps(interfaces["pool"])) + [contract]
    path = Path(work) / (label.replace(" ", "_").replace("/", "_")[:60] + ".json")
    path.write_text(json.dumps(rows))
    return path, rows


def args():
    return sum((["-I", str(i)] for i in INCLUDES), [])


def reference(path, name, fixture):
    run = subprocess.run([opts.driver, "--source", here / "fixtures" / (fixture + ".c"), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, *args()], capture_output=True, text=True,
                         timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "error", "reason": (run.stderr or run.stdout)[-400:]}


def native_route(path, name, source):
    run = subprocess.run([opts.crust, "verify", "--function", name, "--contracts", path, *args(), source],
                         capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": run.stderr[-400:]}


def first_diagnostic(text):
    return next((line.split("error: ", 1)[1] for line in (text or "").splitlines() if "error: " in line),
                (text or "").strip())


def execute(work, fixture, contract):
    """Native corroboration: call through the base pointer (child live, and null), check the result is
    one of the source's literals and what the caller observes; for a consumed record, nothing leaks."""
    folder = Path(tempfile.mkdtemp(dir=work))
    consumed = contract["permissions"][0]["permission"] == "owned"
    shared_mode = contract["permissions"][0]["permission"] == "shared"
    inputs = contract.get("inputs", [])
    scalar = "scalar" in contract["result"]
    call_args = ", ".join(["&b->base"] + ['"xy"' if x["kind"] == "byte_source" else "2" for x in inputs])
    params = ", ".join(["struct vbase *"] + ["const void *" if x["kind"] == "byte_source" else "size_t" for x in inputs])
    literals = [int(t) for t in __import__("re").findall(r"return\s+(-?\d+)\s*;",
                                                       (here / "fixtures" / (fixture + ".c")).read_text())]
    check_result = " && ".join(f"r != {v}" for v in literals) or "0"
    call = (f"int r = {fixture}({call_args});\n  if ({check_result}) return 103;\n" if scalar else
            f"{fixture}({call_args});\n")
    after = ("  return ti_outstanding();\n" if consumed else
             "  if (b->alloc != before.alloc) return 100;\n" +
             ("  if (memcmp(&before, b, sizeof before)) return 101;\n" if shared_mode else "") +
             "  if (b->data && (b->data != before.data || b->cap != before.cap)) return 102;\n"
             "  if (b->data) pool_free(b->alloc, b->data, b->cap);\n  pool_free(&pool, b, sizeof(PoolBuf));\n"
             "  return ti_outstanding();\n")
    # Declared with generic formal types: the call ABI is the same for these pointer and size arguments.
    (folder / "main.c").write_text(
        '#include <stdio.h>\n#include <string.h>\n#include "containers.h"\n' +
        f"{'int' if scalar else 'void'} {fixture}({params});\nint ti_outstanding(void);\n"
        "static int run(int live) {\n  PoolAllocator pool = {1};\n  PoolBuf *b = pool_alloc(&pool, sizeof(PoolBuf));\n"
        "  b->alloc = &pool; b->len = 5; b->cap = 32;\n  b->data = live ? pool_alloc(&pool, 32) : NULL;\n"
        "  PoolBuf before;\n  memcpy(&before, b, sizeof before);\n  " + call + after + "}\n"
        'int main(void) {\n  int r = run(1) + run(0);\n  printf("%d\\n", r);\n  return 0;\n}\n')
    binary = folder / fixture
    built = subprocess.run([opts.clang, "-std=c11", "-g", "-O0", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=undefined", *[f"-I{i}" for i in INCLUDES], folder / "main.c",
                            here / "fixtures" / (fixture + ".c"), shared / "src/allocators.c", "-o", binary],
                           capture_output=True, text=True)
    if built.returncode:
        return "uncompilable: " + built.stderr[-200:]
    run = subprocess.run([binary], capture_output=True, text=True, timeout=60)
    if "ERROR: AddressSanitizer" in run.stderr or "runtime error" in run.stderr:
        return "sanitizer"
    if "release mismatch" in run.stderr:
        return "release mismatch"
    if run.returncode:
        return f"failed {run.returncode}"
    return {"caller_observation": "intact", "entry_states": 2} if int(run.stdout.split()[0]) == 0 else "observed"


def engines(work, graph):
    kernel = subprocess.run([opts.kernel], input=graph, capture_output=True, text=True, timeout=30)
    path = Path(work) / "graph.ir"
    path.write_text(graph)
    lean = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "invocation", path], cwd=work, env=env,
                          capture_output=True, text=True, timeout=120)
    return ("accepted" if kernel.returncode == 0 else kernel.stderr.split()[0]), lean.stdout.strip()


def python_trace(fixture, name, rows, graph, parse_rows):
    source = here / "fixtures" / (fixture + ".c")
    rows, parse_rows = [normalize(r) for r in rows], [normalize(r) for r in parse_rows]
    tx = Translation(opts.clang, [source], [str(i) for i in INCLUDES], [], [], scoped_admission=True)
    trace = {}
    try:
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(parse_rows).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        try:
            check(ast, source, source.read_bytes(), name, graph, rows, tx.files[str(source)],
                  sizes=lambda t: tx.type_sizes(source, [t])[t],
                  records=cache(lambda tag, d=(): record_layout(tx, source, ast, tag, d)),
                  containers=lambda r, n, d, o, a=None: container_layout(tx, source, r, n, d, o, a), trace=trace)
        except (ValueError, KeyError, IndexError, TypeError):
            pass
    finally:
        tx.close()
    return json.loads(json.dumps(trace))


def native_trace(work, fixture, name, rows_path, graph):
    g = Path(work) / "mutated.ir"
    g.write_text(graph)
    run = subprocess.run([opts.crust, "correspond", "--function", name, "--contracts", rows_path, "--graph", g,
                          *args(), here / "fixtures" / (fixture + ".c")], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(run.stdout).get("trace", {})
    except ValueError:
        return {"error": run.stderr[-300:]}


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, graphs = {}, [], {}
    for label, (fixture, contract, expected, reason) in CASES.items():
        path, _ = contracts(work, label, contract)
        p = reference(path, contract["function"], fixture)
        n = native_route(path, contract["function"], here / "fixtures" / (fixture + ".c"))
        r = {"python": p.get("status"), "native": n.get("status"),
             "reason": first_diagnostic(p.get("reason")), "native_reason": first_diagnostic(n.get("reason"))}
        if expected == "verified":
            lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
            graphs[label] = (p.get("lowering") or {}).get("ir", "")
            r["identical"] = ((p.get("lowering") or {}).get("ir") == (n.get("lowering") or {}).get("ir") and
                              p.get("requires") == n.get("trusted_premises") and p.get("ensures") == n.get("ensures")
                              and p.get("source_correspondence") == n.get("source_correspondence"))
            r["execution"] = execute(work, fixture, contract)
            ok = (p.get("status") == "verified_with_trust" and lean == "accepted" and
                  n.get("status") == "native_verified" and r["identical"] and
                  r["execution"] == {"caller_observation": "intact", "entry_states": 2})
        else:
            ok = (p.get("status") == n.get("status") == expected and reason in r["reason"] and
                  r["reason"] == r["native_reason"])
        r["qualified"] = bool(ok)
        report[label] = r
        print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(r)[:300]}")
        if not ok:
            failures.append(label)

    # Existing one-formal void providers: their graphs equal the M1 receipts' (tests/contracts/borrowed_receivers).
    for name, mode in EXISTING.items():
        contract = {"function": name, "linkage": "external", "evidence": "definition",
                    "permissions": [{"parameter": 0, "permission": mode}], "effects": [], "result": {"void": True},
                    "entry": POOL}
        path, _ = contracts(work, name, contract)
        source = root / "tests/contracts/borrowed_receivers/fixtures" / (name + ".c")
        n = native_route(path, name, source)
        committed = json.loads((root / f"tests/contracts/provider_signatures/m1_graphs/{name}.{mode}.ir.json").read_text())
        ok = n.get("status") == "native_verified" and (n.get("lowering") or {}).get("ir") == committed["ir"]
        report[f"existing {name} ({mode})"] = {"native": n.get("status"), "graph_unchanged": ok}
        print(f"{'ok  ' if ok else 'FAIL'} existing one-formal void provider {name} ({mode}): graph unchanged")
        if not ok:
            failures.append(f"existing {name}")

    report["mutations"] = {}
    for label, case, replacements, contract_change in MUTATIONS:
        fixture, contract, _, _ = CASES[case]
        graph = graphs[case]
        for before, after in replacements:
            assert before in graph, (label, before)
            graph = graph.replace(before, after)
        kernel, lean = engines(work, graph)
        corrupted = dict(contract, **(contract_change or {}))
        if contract_change and "inputs" in contract_change and not contract_change["inputs"]:
            corrupted.pop("inputs")
        rows_path, rows = contracts(work, label, corrupted)
        _, own = contracts(work, label + " source", contract)
        py = python_trace(fixture, contract["function"], rows, graph, own)
        na = native_trace(work, fixture, contract["function"], rows_path, graph)
        same = all(py.get(k) == na.get(k) for k in ("needs", "refused", "result", "binding", "paths"))
        ok = kernel == "accepted" and lean == "accepted" and bool(py.get("refused")) and same
        report["mutations"][label] = {"kernel": kernel, "lean": lean, "python": py.get("refused"),
                                      "native": na.get("refused"), "identical_traces": same}
        print(f"{'ok  ' if ok else 'FAIL'} {label}: kernel {kernel}, Lean {lean}, correspondence "
              f"{py.get('refused')!r} (traces identical: {same})")
        if not ok:
            failures.append("mutation " + label)

    report["failures"] = failures
    (opts.results / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else
          f"All {len(CASES)} provider-signature cases, {len(EXISTING)} existing providers and "
          f"{len(MUTATIONS)} corruptions qualified.")
    raise SystemExit(1 if failures else 0)
