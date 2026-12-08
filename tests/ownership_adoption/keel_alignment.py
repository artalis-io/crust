"""Keel production integration under the published allocator alignment contract.

Runs on the unmodified Keel source at the pinned `keel-alignment` revision
`e987b54d`. The contract was merged in PR #583, and Keel CI run 47679504782
passed at that revision.

1. **Configuration.** Keel's own build configures the allocation alignment
   with `make alloc-alignment`, which writes `build/alloc_config/<n>`. The
   configured header must be the one the published contract pins.
2. **`buf_destroy`**, under its frozen E1–E7 entry contract.
3. **The factory `kl_http_body_reader_buffer`**, under the published contract
   (`buffer_factory.published.json`). `kl_malloc`'s alignment is derived from
   `KL_ALLOC_ALIGNMENT` and bound from the configured header.
4. **Controls:**
   - the committed contract with no alignment is still rejected (CR008);
   - an unbound literal 8 verifies (literal semantics are preserved) but
     carries no binding, so it is not admissible as the published contract.
5. **Factory exit compatibility:** Lean `compose-run` on the qualified route's
   graphs, and the native composition report against Lean's at every exit.
6. **Source-bound factory-to-destructor composition:**
   - native `crust compose` (`native_verified`);
   - its composition binding equal to the Python reference binding
     (`composition_correspondence.check`).

Steps 2 and 3 require both the Python/Lean route (`verified_with_trust`, Lean
replay accepted) and the native route (`native_verified`), with identical
binding records and trusted premises. With `--write`, the receipts are written
as the committed ones; otherwise they are compared with them.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PIN = "e987b54dd1d05cc5d1a0ef4205b417a663a341c8"
CONFIGURED_SHA256 = "1dfa4738e8b92fb99d56981794e1c7c0e945a9796226732a7d296308828c8a04"
SOURCE = "src/protocols/http/http_body_reader_buffer.c"
FACTORY, DESTROY = "kl_http_body_reader_buffer", "buf_destroy"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMMITTED = HERE / "keel/alignment"

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("root", "driver", "crust", "kernel", "lean", "clang", "audit", "system", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--write", action="store_true", help="write the receipts as the committed ones")
opts = cli.parse_args()
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission"), str(ROOT / "tests/contracts/exported_records")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from record_members import container_layout  # noqa: E402
from composition_correspondence import check as bind_composition, _container  # noqa: E402
from compose_compare import compare as compare_exits  # noqa: E402
from lean_model import model_directory  # noqa: E402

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

# 1. Keel's own configuration of the allocation alignment.
make = subprocess.run(["make", "-C", str(root), "alloc-alignment"], capture_output=True, text=True, timeout=600)
match = re.search(r"KL_ALLOC_ALIGNMENT=(\d+) platform=(\S+) origin=\[([^\]]*)\] allocator-guarantee=(\d+)", make.stdout)
directory = re.search(r"configured include directory[^:]*: (\S+)", make.stdout)
configured = root / directory.group(1) if directory else None
config_header = configured / "keel/alloc_config.h" if configured else None
config_sha = hashlib.sha256(config_header.read_bytes()).hexdigest() if config_header and config_header.exists() else None
keel_config = {"value": int(match.group(1)), "platform": match.group(2), "origin": match.group(3),
               "allocator_guarantee": int(match.group(4)), "include_directory": str(configured),
               "header_sha256": config_sha} if match else None
check("Keel configures its allocation alignment (make alloc-alignment)", bool(keel_config and config_sha), keel_config)
check("the configured header is the one the published contract pins", config_sha == CONFIGURED_SHA256, config_sha)

includes = [configured, root / "include", root / "src"]
inc = sum((["-I", str(i)] for i in includes), [])
source = root / SOURCE
contracts = {"destroy": HERE / "keel/buf_destroy.json", "factory": HERE / "keel/buffer_factory.published.json",
             "factory-committed": HERE / "keel/buffer_factory.json"}


def python_route(function, contract):
    run = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", function, "--contracts",
                          str(contract), "--lean", str(opts.lean), *inc, "--system", str(opts.system)],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"status": "<none>", "reason": run.stderr[-300:]}


def native_route(args):
    run = subprocess.run([str(opts.crust), *args], capture_output=True, text=True, timeout=1800)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "<none>", "reason": run.stderr[-300:]}


receipts = {}
with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    # 2-3. buf_destroy and the factory, both routes.
    for key, function in (("destroy", DESTROY), ("factory", FACTORY)):
        p = python_route(function, contracts[key])
        n = native_route(["verify", "--function", function, "--contracts", str(contracts[key]), *inc, "--system",
                          str(opts.system), str(source)])
        lean = p.get("witness", {}).get("verdict") if isinstance(p.get("witness"), dict) else None
        check(f"{function}: Python/Lean verified_with_trust with Lean replay accepted",
              p.get("status") == "verified_with_trust" and lean == "accepted", {"status": p.get("status"), "lean": lean,
                                                                                  "reason": p.get("reason")})
        check(f"{function}: native native_verified", n.get("status") == "native_verified",
              {"status": n.get("status"), "reason": n.get("reason")})
        check(f"{function}: identical binding records and trusted premises",
              p.get("alignment_binding") == n.get("alignment_binding") and p.get("requires") == n.get("trusted_premises"))
        check(f"{function}: identical lowered graph", (p.get("lowering") or {}).get("ir") == (n.get("lowering") or {}).get("ir"))
        receipts[key] = {"python": p, "native": n}
    binding = (receipts["factory"]["native"].get("alignment_binding") or [{}])[0]
    check("factory: kl_malloc's alignment is bound from KL_ALLOC_ALIGNMENT in the configured header",
          binding.get("constant") == "KL_ALLOC_ALIGNMENT" and binding.get("value") == (keel_config or {}).get("value") and
          binding.get("configuration_header", {}).get("sha256") == CONFIGURED_SHA256 and
          binding.get("mechanisms", {}).get("preprocessor") == binding.get("mechanisms", {}).get("constant_expression"),
          binding)

    # 4. Controls.
    p = python_route(FACTORY, contracts["factory-committed"])
    n = native_route(["verify", "--function", FACTORY, "--contracts", str(contracts["factory-committed"]), *inc,
                      "--system", str(opts.system), str(source)])
    check("control: the committed contract without alignment is rejected (CR008), both routes",
          p.get("status") == n.get("status") == "rejected" and "CR008" in p.get("reason", "") and
          "CR008" in n.get("reason", ""), {"python": p.get("reason", "")[:80], "native": n.get("reason", "")[:80]})
    literal = json.loads(contracts["factory"].read_text())
    acquire, = [r for r in literal if r["function"] == "kl_malloc"]
    acquire["parameter"]["alignment"] = 8
    (work / "literal.json").write_text(json.dumps(literal))
    n = native_route(["verify", "--function", FACTORY, "--contracts", str(work / "literal.json"), *inc, "--system",
                      str(opts.system), str(source)])
    check("control: an unbound literal 8 verifies but carries no binding: not admissible as the published contract",
          n.get("status") == "native_verified" and "alignment_binding" not in n and
          not any("KL_ALLOC_ALIGNMENT" in t for t in n.get("trusted_premises", [])), n.get("status"))

    # 5. Exit compatibility: Lean compose-run and per-exit agreement with the native composition.
    model = model_directory(opts.lean, ("ResourceCFG",), scratch=str(work), formal=ROOT / "formal/lean").path
    (work / "Run.lean").write_text("import ResourceCFG\n")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(model)}
    a, b = work / "producer.ir", work / "consumer.ir"
    a.write_text(receipts["factory"]["python"]["lowering"]["ir"])
    b.write_text(receipts["destroy"]["python"]["lowering"]["ir"])
    verdict = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "compose-run", str(a), str(b)], cwd=work,
                             env=env, capture_output=True, text=True, timeout=1200).stdout.strip()
    exits = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "compose-exits", str(a), str(b)], cwd=work,
                           env=env, capture_output=True, text=True, timeout=1200).stdout.splitlines()
    native_exits = subprocess.run([str(opts.kernel), "--compose", str(a), str(b)], capture_output=True, text=True,
                                  timeout=600).stdout.splitlines()
    problem = compare_exits(native_exits, exits)
    check("exit compatibility: Lean compose-run accepts the factory's exits for buf_destroy's entry", verdict == "accepted",
          verdict)
    check("exit compatibility: the native composition agrees with Lean at every exit", not problem, problem)
    compatible = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "compose", str(a), str(b)], cwd=work,
                                env=env, capture_output=True, text=True, timeout=600).stdout.strip()
    check("exit compatibility: Lean compose finds the factory's exit declarations compatible with buf_destroy's entry",
          compatible == "compatible", compatible)
    # Controls: a consumer premising another extent member, or a stronger alignment, is incompatible.
    text = b.read_text()
    for label, altered in (("extent member len", text.replace("entry_child 3 3 nullable", "entry_child 3 2 nullable")
                            .replace("member 0 3 ulong 64 448", "member 0 2 ulong 64 384")),
                           ("entry alignment 16", text.replace("entry_record 1 0 2 8", "entry_record 1 0 2 16"))):
        path = work / "altered.ir"
        path.write_text(altered)
        outcome = subprocess.run([str(opts.lean), "--run", str(work / "Run.lean"), "compose", str(a), str(path)], cwd=work,
                                 env=env, capture_output=True, text=True, timeout=600).stdout.strip()
        check(f"exit compatibility control: an altered consumer ({label}) is incompatible",
              altered != text and outcome == "incompatible", outcome)

    # 6. Source-bound composition: native crust compose, and the reference binding.
    destroy_rows = json.loads(contracts["destroy"].read_text())
    pair = json.loads(contracts["factory"].read_text()) + [r for r in destroy_rows if r.get("function") == DESTROY]
    (work / "pair.json").write_text(json.dumps(pair))
    composed = native_route(["compose", "--producer", FACTORY, "--consumer", DESTROY, "--contracts", str(work / "pair.json"),
                             *inc, "--system", str(opts.system), str(source)])
    check("source-bound composition: native crust compose issues native_verified",
          composed.get("status") == "native_verified" and composed.get("verdict", {}).get("kind") ==
          "source-bound abstract provider composition", {"status": composed.get("status"), "reason": composed.get("reason")})
    sides = []
    try:
        for name, rows, flatten in ((FACTORY, json.loads(contracts["factory"].read_text()), True), (DESTROY, destroy_rows, False)):
            normalized = [normalize(r) for r in rows]
            tx = Translation(opts.clang, [source], [str(i) for i in includes], [], [str(opts.system)], scoped_admission=True)
            lowering_rows = normalized
            if flatten:  # the producer's contract carries the derived alignment: lower with the bound value
                import derived_alignment
                derived = [r for r in normalized if derived_alignment.derived(r) is not None]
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
            sides.append(dict(tx=tx, source=source, ast=ast, row=row, graph=tx.lowered[name]["ir"], layout=layout))
        reference_binding = bind_composition(*sides)
    except (ValueError, KeyError, IndexError, TypeError) as error:
        reference_binding = "refused: " + str(error)
    finally:
        for side in sides:
            side["tx"].close()
    check("source-bound composition: the native binding equals the reference binding",
          reference_binding == composed.get("composition_binding"),
          {"reference": reference_binding, "native": composed.get("composition_binding")})
    receipts["composition"] = {"native": composed, "reference_binding": reference_binding,
                               "lean_compose_run": verdict, "keel_configuration": keel_config}

# Receipts: written once as the committed ones, compared on every later run.
STABLE = ("status", "requires", "trusted_premises", "lowering", "alignment_binding", "contracts_sha256", "ownership",
          "ensures", "source_correspondence", "composition_binding", "composition", "verdict", "lean_replay",
          "source_sha256")


def stable(receipt):
    out = {k: receipt.get(k) for k in STABLE if k in receipt}
    if isinstance(receipt.get("witness"), dict):
        out["witness"] = {k: receipt["witness"].get(k) for k in ("verdict", "graph_sha256", "engine")}
    return out


summary = {"keel_revision": PIN, "keel_configuration": keel_config,
           "receipts": {k: {route: stable(r) if isinstance(r, dict) and "status" in r else r for route, r in v.items()}
                        for k, v in receipts.items()}}
opts.results.mkdir(parents=True, exist_ok=True)
(opts.results / "keel_alignment.json").write_text(json.dumps({**summary, "checks": checks}, indent=1))
COMMITTED.mkdir(parents=True, exist_ok=True)
for name, content in summary["receipts"].items():
    path = COMMITTED / f"{name}.receipt.json"
    # The checkout's location is not part of the receipt.
    text = json.dumps(content, indent=1, sort_keys=True).replace(str(root), "<keel>") + "\n"
    if opts.write:
        path.write_text(text)
    else:
        check(f"receipt {name} equals the committed receipt", path.exists() and path.read_text() == text)
if failures:
    raise SystemExit(f"{len(failures)} Keel alignment integration checks failed")
print("Keel production integration under the published alignment contract: verified by both routes")
