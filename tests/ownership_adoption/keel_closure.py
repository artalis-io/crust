"""Keel buffered reader at `ee63966`: L1 contract closure, source-bound, both routes.

The five functions of the unmodified `src/protocols/http/http_body_reader_buffer.c` (Keel `ee63966`,
the keel-alignment pin, configured by Keel's own `make alloc-alignment`) are each a verified provider
(`keel_alignment.py`, `keel_borrowed.py`): the factory `kl_http_body_reader_buffer`, `buf_on_data`,
`buf_on_complete`, `buf_on_error` and `buf_destroy`. This check composes their contracts: every
return of a producer is checked against a consumer's entry premises (Lean `closureAt`, native
`crust-ir --closure`), for the edges

    factory -> buf_on_data, buf_on_complete, buf_on_error
    buf_on_data -> buf_on_data (the append closure), buf_on_complete, buf_on_error, buf_destroy
    buf_on_complete, buf_on_error -> buf_destroy

(factory -> buf_destroy is the existing source-bound composition of keel_alignment.py).

1. **Providers, Python/Lean route.** Each function is admitted and verified by the reference route
   (`verified_with_trust`, Lean replay accepted) under its published contract.
2. **Each edge, native route.** `crust closure` lowers both functions, checks source correspondence,
   the independent closure binding (one configured translation unit; the same container
   declaration; first member; descriptor, owned and extent members; each premised scalar bound to
   its declaration) and the closure: `native_verified`, kind "source-bound abstract contract
   closure". Its lowered graphs are the reference route's.
3. **Each edge, reference.** The reference binding (`closure_correspondence.check`) equals the native
   one, and Lean `closure-exits` on the reference route's graphs is accepted and identical to the
   native report at every return (native-only annotations removed). The append closure's returns
   are classified by value (0 and -1); every one of each meets the premises.
4. **Controls on the production source:** a shared provider's return (buf_on_complete) does not
   establish buf_on_data's scalars; a consumer premising an unconditional `len <= max_size`, or an
   initialized prefix of `cap` bytes, is not closed; a consumer naming another extent member or a
   stronger alignment is outside the binding.

Abstract contract closure only: it establishes no C call sequence (that Keel calls these functions,
with the factory's record as receiver, nothing intervening), no indirect dispatch, no ordering, no
lifecycle, and no external premise (the byte-source premises at the callback sites, the allocator
contracts) about any actual caller.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PIN = "ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278"
CONFIGURED_SHA256 = "1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04"
SOURCE = "src/protocols/http/http_body_reader_buffer.c"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMMITTED = HERE / "keel/closure" / PIN[:12] / "closure.receipt.json"
FUNCTIONS = {"factory": "kl_http_body_reader_buffer", "append": "buf_on_data", "complete": "buf_on_complete",
             "error": "buf_on_error", "destroy": "buf_destroy"}
EDGES = [("factory", "append"), ("append", "append"), ("append", "complete"), ("append", "error"),
         ("append", "destroy"), ("factory", "complete"), ("factory", "error"), ("complete", "destroy"),
         ("error", "destroy")]

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "driver", "crust", "kernel", "lean", "clang", "audit", "system", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--write", action="store_true", help="write the receipt as the committed one")
opts = cli.parse_args()
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from record_members import container_layout  # noqa: E402
from composition_correspondence import _container  # noqa: E402
from closure_correspondence import check as bind_closure  # noqa: E402
from lean_model import model_directory  # noqa: E402
import derived_alignment  # noqa: E402

failures, checks = [], []


def check(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:300] if detail is not None else ''}")
    checks.append({"check": label, "ok": bool(ok), "detail": detail})
    if not ok:
        failures.append(label)


root = opts.root.resolve()
revision = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"], capture_output=True,
                       text=True).stdout.strip()
check("Keel is the pinned revision, with unmodified tracked sources", revision == PIN and not dirty,
      {"revision": revision, "modified": dirty[:200]})
make = subprocess.run(["make", "-C", str(root), "alloc-alignment"], capture_output=True, text=True, timeout=600)
directory = re.search(r"configured include directory[^:]*: (\S+)", make.stdout)
configured = root / directory.group(1) if directory else None
header = configured / "keel/alloc_config.h" if configured else None
config_sha = hashlib.sha256(header.read_bytes()).hexdigest() if header and header.exists() else None
check("Keel configures its allocation alignment, with the pinned configured header", config_sha == CONFIGURED_SHA256,
      config_sha)
includes = [configured, root / "include", root / "src"]
inc = sum((["-I", str(i)] for i in includes), [])
source = root / SOURCE

# The published contracts: the factory's (with its bound alignment), and each provider's.
keel = HERE / "keel"
factory_rows = json.loads((keel / f"buffer_factory.published.{PIN[:8]}.json").read_text())
append_rows = json.loads((keel / "buf_on_data.json").read_text())


def own_row(path, name):
    row, = [r for r in json.loads((keel / path).read_text()) if r["function"] == name]
    return row


ROWS = {"factory": next(r for r in factory_rows if r["function"] == FUNCTIONS["factory"]),
        "append": own_row("buf_on_data.json", "buf_on_data"),
        "complete": own_row("buf_on_complete.json", "buf_on_complete"),
        "error": own_row("buf_on_error.json", "buf_on_error"),
        "destroy": own_row("buf_destroy.json", "buf_destroy")}
REALLOC = next(r for r in append_rows if r["function"] == "kl_realloc")


def interface(producer):
    """The interface rows: the factory's published ones (with its alignment binding) and kl_realloc (R1-R5,
    bound in kl_realloc.contract.ee63966.json) when the factory is the producer; buf_on_data's otherwise."""
    if producer == "factory":
        return [r for r in factory_rows if r["function"] != FUNCTIONS["factory"]] + [REALLOC]
    return [r for r in append_rows if r.get("linkage") == "external"]


def pair_rows(a, b, consumer_row=None):
    return interface(a) + [ROWS[a]] + ([consumer_row or ROWS[b]] if (a, consumer_row) != (b, None) else [])


def python_route(function, contract):
    run = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", function, "--contracts",
                          str(contract), "--lean", str(opts.lean), *inc, "--system", str(opts.system)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "<none>", "reason": run.stderr[-300:]}


def native_closure(a, b, contract):
    run = subprocess.run([str(opts.crust), "closure", "--producer", FUNCTIONS[a], "--consumer", FUNCTIONS[b],
                          "--contracts", str(contract), *inc, "--system", str(opts.system), str(source)],
                         capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "<none>", "reason": run.stderr[-300:]}


def norm(lines):
    out = []
    for d in lines:
        d = json.loads(d) if isinstance(d, str) else json.loads(json.dumps(d))
        if isinstance(d.get("state"), dict):
            for a in d["state"].get("live", []):
                a.pop("native", None)
        out.append(json.dumps(d, sort_keys=True))
    return sorted(out)


def side(name, other, rows):
    """The reference binding's view of one function: its own configured parse and layout, under the pair's
    rows other than the other function's own definition row (as the native route lowers each function)."""
    normalized = [normalize(r) for r in rows if r["function"] != other or other == name]
    tx = Translation(opts.clang, [source], [str(i) for i in includes], [], [str(opts.system)], scoped_admission=True)
    row, = [r for r in normalized if r["function"] == name]
    flatten = row["effect"] == "exported_record"
    lowering_rows = normalized
    derived = [r for r in normalized if derived_alignment.derived(r) is not None]
    if derived:
        bound = [derived_alignment.bind(r, target=tx.profile["target"], profile=tx.profile,
                                        dependencies=tx.unit_dependencies(source), digests=tx.files,
                                        macros=derived_alignment.parse_macros(tx.unit_macros(source)),
                                        constant_expression=tx.constant_layout) for r in derived]
        lowering_rows = derived_alignment.bound_rows(normalized, bound)
    ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(lowering_rows).encode(),
                      literal_array_bounds=True, layout_operands=True, resource_operands=True)
    row, = [r for r in lowering_rows if r["function"] == name]
    record_, type_name = _container(ast, row["parameter"]["container"])
    acquire = [r for r in lowering_rows if r.get("effect") == "allocator_acquire"][0]
    decl = [d for d in ast["inner"] if d.get("kind") == "FunctionDecl" and d.get("name") == acquire["function"]][0]
    params = [c for c in decl.get("inner", []) if c["kind"] == "ParmVarDecl"]
    pointer = params[acquire["parameter"]["descriptor"]]["type"]["qualType"]
    by_name = {f["name"]: f for f in record_.get("inner", []) if f.get("kind") == "FieldDecl"}
    layout = container_layout(tx, source, record_, type_name, (pointer,), {by_name[row["parameter"]["owned"]]["id"]},
                              ast if flatten else None)
    return dict(tx=tx, source=source, ast=ast, row=row, graph=tx.lowered[name]["ir"], layout=layout)


def reference_binding(a, b, rows):
    sides = []
    try:
        sides = [side(FUNCTIONS[a], FUNCTIONS[b], rows), side(FUNCTIONS[b], FUNCTIONS[a], rows)]
        return bind_closure(*sides)
    except (ValueError, KeyError, IndexError, TypeError) as error:
        return "refused: " + str(error)
    finally:
        for s in sides:
            s["tx"].close()


receipt = {"keel_revision": PIN, "keel_configured_header_sha256": config_sha, "edges": {}, "controls": {}}
with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    model = model_directory(opts.lean, ("ResourceCFG",), scratch=str(work), formal=ROOT / "formal/lean").path
    (work / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(model)}

    def lean_closure(producer_ir, consumer_ir):
        a, b = work / "producer.ir", work / "consumer.ir"
        a.write_text(producer_ir)
        b.write_text(consumer_ir)
        run = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "closure-exits", str(a), str(b)],
                             cwd=work, env=env, capture_output=True, text=True, timeout=1800)
        return run.stdout.splitlines()

    # 1. Each provider, reference route, under its published contract.
    graphs = {}
    for key, name in FUNCTIONS.items():
        rows = (factory_rows if key == "factory" else interface("append") + [ROWS[key]])
        path = work / f"{key}.json"
        path.write_text(json.dumps(rows))
        p = python_route(name, path)
        lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
        check(f"{name}: Python/Lean verified_with_trust with Lean replay accepted",
              p.get("status") == "verified_with_trust" and lean == "accepted",
              {"status": p.get("status"), "lean": lean, "reason": p.get("reason")})
        graphs[key] = (p.get("lowering") or {}).get("ir")

    # 2-3. Each edge: native route and reference.
    for a, b in EDGES:
        label = f"{FUNCTIONS[a]} -> {FUNCTIONS[b]}"
        rows = pair_rows(a, b)
        path = work / f"pair-{a}-{b}.json"
        path.write_text(json.dumps(rows))
        n = native_closure(a, b, path)
        check(f"{label}: native crust closure issues native_verified (source-bound abstract contract closure)",
              n.get("status") == "native_verified" and
              n.get("verdict", {}).get("kind") == "source-bound abstract contract closure",
              {"status": n.get("status"), "reason": n.get("reason")})
        lowered = {x["function"]: x["lowering"]["ir"] for x in n.get("providers", [])}
        check(f"{label}: the native route's graphs are the reference route's",
              lowered.get(FUNCTIONS[a]) == graphs[a] and lowered.get(FUNCTIONS[b]) == graphs[b])
        ref = reference_binding(a, b, rows)
        check(f"{label}: the native closure binding equals the reference binding", ref == n.get("closure_binding"),
              {"reference": ref, "native": n.get("closure_binding")})
        lean = lean_closure(graphs[a], graphs[b])
        native_report = n.get("composition", {}).get("report", [])
        check(f"{label}: Lean closure-exits accepts, identical to the native report at every return",
              lean[-1:] == ['{"verdict":"accepted"}'] and norm(lean) == norm(native_report),
              {"lean": lean[-1:], "lines": [len(lean), len(native_report)]})
        returns = [json.loads(x) for x in lean if '"return"' in x]
        values = {}
        for r in returns:
            values[r["return"]] = values.get(r["return"], 0) + 1
        record = {"native_status": n.get("status"), "kind": n.get("verdict", {}).get("kind"),
                  "closure_binding": n.get("closure_binding"), "reference_binding_equal": ref == n.get("closure_binding"),
                  "lean_verdict": json.loads(lean[-1])["verdict"] if lean else None, "returns": values,
                  "report_sha256": hashlib.sha256("\n".join(norm(lean)).encode()).hexdigest(),
                  "graphs_sha256": [hashlib.sha256((graphs[a] or "").encode()).hexdigest(),
                                    hashlib.sha256((graphs[b] or "").encode()).hexdigest()]}
        if (a, b) == ("append", "append"):
            check("append closure: both return values (0 and -1) occur, and every return of each meets every premise",
                  set(values) == {"0", "-1"} and all(r["E5"] and all(r["E8"]) and all(r["E9"]) and r["E10"]
                                                     for r in returns), values)
        receipt["edges"][f"{a}->{b}"] = record

    # 4. Controls on the production source.
    def control(label, a, b, consumer_row, expect, premise=None):
        rows = pair_rows(a, b, consumer_row)
        path = work / f"control-{len(receipt['controls'])}.json"
        path.write_text(json.dumps(rows))
        n = native_closure(a, b, path)
        report = n.get("composition", {}).get("report", [])
        failed = [k for r in report if isinstance(r, dict) and "return" in r
                  for k in ("E5", "E8", "E9", "E10") if r.get(k) is False or (isinstance(r.get(k), list) and not all(r[k]))]
        ok = n.get("status") == expect and (premise is None or premise in failed)
        check(f"control: {label}: {expect}", ok, {"status": n.get("status"), "reason": (n.get("reason") or "")[:160],
                                                  "failed": sorted(set(failed))})
        receipt["controls"][label] = {"status": n.get("status"), "failed_premises": sorted(set(failed))}

    control("a shared provider's return does not establish buf_on_data's scalars (buf_on_complete -> buf_on_data)",
            "complete", "append", None, "rejected", "E8")
    strict = json.loads(json.dumps(ROWS["complete"]))
    strict["entry"].update(scalars=["len", "cap", "max_size"], relations=[{"le": ["len", "cap"]}, {"le": ["len", "max_size"]}])
    control("a consumer premising an unconditional len <= max_size is not closed (buf_on_data -> strict buf_on_complete)",
            "append", "complete", strict, "rejected", "E9")
    prefix = json.loads(json.dumps(ROWS["complete"]))
    # A live child (as buf_on_data's): with a null child the consumer itself could not establish its own
    # premise again at its return.
    prefix["entry"].update(scalars=["len", "cap", "max_size"], initialized="cap", nullable=False)
    control("a consumer premising the first cap bytes initialized is not closed (buf_on_data -> buf_on_complete)",
            "append", "complete", prefix, "rejected", "E10")
    other = json.loads(json.dumps(ROWS["complete"]))
    other["entry"]["extent"] = "len"
    control("a consumer naming another extent member is outside the binding", "append", "complete", other, "unsupported")
    aligned = json.loads(json.dumps(ROWS["complete"]))
    aligned["entry"]["alignment"] = 16
    control("a consumer premising a stronger alignment is outside the binding", "factory", "complete", aligned,
            "unsupported")

STABLE = json.dumps(receipt, sort_keys=True, indent=1)
if opts.write:
    COMMITTED.parent.mkdir(parents=True, exist_ok=True)
    COMMITTED.write_text(STABLE + "\n")
else:
    committed = COMMITTED.read_text().strip() if COMMITTED.exists() else None
    check("the closure receipt equals the committed one", committed == STABLE,
          None if committed == STABLE else "differs (rerun with --write after review)")
opts.results.mkdir(parents=True, exist_ok=True)
(opts.results / "keel_closure.json").write_text(json.dumps({**receipt, "checks": checks}, indent=1))
print(f"{len(checks) - len(failures)}/{len(checks)} checks")
sys.exit(1 if failures else 0)
