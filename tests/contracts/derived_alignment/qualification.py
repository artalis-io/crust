"""Qualify alignment derived from a public compile-time configuration constant.

A synthetic library, `lib/allocator.h`, defines `LIB_ALLOC_ALIGNMENT` from a
generated `lib/alloc_config.h`, as Keel's `KL_ALLOC_ALIGNMENT` is defined. Each
case configures that header in its own include directory. The fixture is a
typed-record allocator-instance provider whose record needs 8-byte alignment.

Every case runs through both routes:

- the Python/Lean qualified route, `crust-contracts`;
- the native route, `crust verify`.

They must agree on the status, on the refusal reason, on the binding record and
on the trusted premises.

**Controls:**

- the configuration header is not a dependency of the unit;
- the constant is missing;
- the constant is function-like or not constant;
- the value is invalid (12, 8192, 0);
- the alignment is insufficient (4, rejected by the kernel);
- the configuration differs from the pinned identity;
- a substituted header earlier in the include path;
- changed header contents;
- the extraction mechanisms disagree: the unit redefines the constant after
  the header, and the native qualification build skews one mechanism;
- the target is wrong;
- the contract is malformed: no provenance, or an extra numeric key;
- a coordinated contract and graph corruption, run through both
  correspondence checkers with identical traces required;
- an unbound literal substituted for the derived alignment. It still verifies
  (literal semantics are preserved) but carries no binding provenance.

Synthetic; not evidence.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("crust", "crust-fault", "driver", "lean", "clang", "audit"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
TYPED = ROOT / "tests/contracts/typed_instances"
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check as correspond, macro_table  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402

failures = []
STATUS = {"verified_with_trust": "native_verified", "rejected": "rejected", "unsupported": "unsupported"}
TARGET = subprocess.check_output([str(opts.clang), "--no-default-config", "-print-effective-triple"], text=True).strip()
# A target that differs from the configured one on every platform (the control must not
# name the host's own triple).
OTHER_TARGET = "aarch64-unknown-linux-gnu" if TARGET.startswith("x86_64") else "x86_64-unknown-linux-gnu"
assert OTHER_TARGET != TARGET
PROVENANCE = {"library": "synthetic", "revision": "fixture", "qualification": "tests/contracts/derived_alignment"}
CONFIG = {8: "#define LIB_ALLOC_ALIGNMENT_CONFIGURED 8\n"}


def record(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:300] if detail is not None else ''}")
    if not ok:
        failures.append(label)


def header(text):
    return f"#ifndef LIB_ALLOC_CONFIG_H\n#define LIB_ALLOC_CONFIG_H\n{text}#endif\n"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def spec(config_sha, **changes):
    s = {"constant": "LIB_ALLOC_ALIGNMENT", "include": "lib/allocator.h", "configuration_header": "lib/alloc_config.h",
         "configuration_sha256": config_sha, "target": TARGET, "provenance": PROVENANCE}
    s.update(changes)
    return s


def rows(function, alignment):
    base = json.loads((TYPED / "interfaces.json").read_text())["pool"]
    base = json.loads(json.dumps(base))
    acquire, = [r for r in base if r["effect"] == "allocator_acquire"]
    acquire["parameter"]["alignment"] = alignment
    return base + [{"function": function, "linkage": "external", "effect": "scalar_function", "evidence": "definition",
                    "parameter": [{"allocator": 0}]}]


with tempfile.TemporaryDirectory() as work:
    work = Path(work).resolve()

    def configured(name, text, substitute=None):
        """An include root holding lib/alloc_config.h with `text`; optionally a substitute root before it."""
        root = work / name
        (root / "lib").mkdir(parents=True)
        (root / "lib/alloc_config.h").write_text(text)
        roots = [root]
        if substitute is not None:
            sub = work / (name + "-substitute")
            (sub / "lib").mkdir(parents=True)
            (sub / "lib/alloc_config.h").write_text(substitute)
            roots = [sub, root]
        return roots

    def run_both(label, fixture, function, contract, roots, expect=None, reason=None):
        path = work / f"{label.replace(' ', '_')}.json"
        path.write_text(json.dumps(contract))
        includes = [*roots, HERE / "include", TYPED / "include"]
        inc = sum((["-I", str(i)] for i in includes), [])
        source = HERE / "fixtures" / fixture
        py = subprocess.run([str(opts.driver), "--source", str(source), "--admit-function", function, "--contracts",
                             str(path), "--lean", str(opts.lean), *inc], capture_output=True, text=True, timeout=1800)
        try:
            p = json.loads(py.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            p = {"status": "<none>", "reason": py.stderr[-200:]}
        na = subprocess.run([str(opts.crust), "verify", "--function", function, "--contracts", str(path), *inc,
                             str(source)], capture_output=True, text=True, timeout=1800)
        try:
            n = json.loads(na.stdout)
        except ValueError:
            n = {"status": "<none>", "reason": na.stderr[-200:]}
        problems = []
        if STATUS.get(p.get("status")) != n.get("status"):
            problems.append(f"status Python {p.get('status')} native {n.get('status')}")
        if p.get("status") == "unsupported" and p.get("reason") != n.get("reason"):
            problems.append(f"reason Python {p.get('reason')!r} native {n.get('reason')!r}")
        if p.get("alignment_binding") != n.get("alignment_binding"):
            problems.append("binding records differ")
        if p.get("status") == "verified_with_trust" and p.get("requires") != n.get("trusted_premises"):
            problems.append("trusted premises differ")
        if expect and n.get("status") != expect:
            problems.append(f"expected {expect}")
        if reason and reason not in (n.get("reason") or ""):
            problems.append(f"expected reason {reason!r}")
        record(label, not problems, {"python": p.get("status"), "native": n.get("status"),
                                     "reason": (n.get("reason") or "")[:90], "problems": problems})
        return p, n, path, inc, source

    valid = header(CONFIG[8])
    roots8 = configured("config8", valid)

    # Positive: bound, verified by both, with identical provenance.
    p, n, _, _, _ = run_both("bound constant", "bound.c", "bound", rows("bound", {"derived": spec(sha(valid))}), roots8,
                             "native_verified")
    b = n.get("alignment_binding") or [{}]
    record("bound constant: the binding records both mechanisms, the header identity and the provenance",
           b[0].get("value") == 8 and b[0].get("mechanisms") == {"preprocessor": 8, "constant_expression": 8} and
           b[0].get("configuration_header", {}).get("sha256") == sha(valid) and b[0].get("provenance") == PROVENANCE and
           any("is LIB_ALLOC_ALIGNMENT, bound from" in t for t in n.get("trusted_premises", [])), b[0])

    cases = [
        ("configuration header not a dependency", "unbound.c", "unbound", valid, None, {}, "is not a dependency"),
        ("constant missing", "bound.c", "bound", header("/* no value */\n"), None, {}, "is not defined by the analysed unit"),
        ("function-like constant", "bound.c", "bound", header("#define LIB_ALLOC_ALIGNMENT_CONFIGURED(x) 8\n"), None, {},
         "not an object-like integer constant"),
        ("nonconstant value", "bound.c", "bound", header("extern int lib_alignment;\n#define LIB_ALLOC_ALIGNMENT_CONFIGURED lib_alignment\n"),
         None, {}, "not an object-like integer constant"),
        ("invalid value 12", "bound.c", "bound", header("#define LIB_ALLOC_ALIGNMENT_CONFIGURED 12\n"), None, {},
         "not a power of two up to 4096"),
        ("invalid value 8192", "bound.c", "bound", header("#define LIB_ALLOC_ALIGNMENT_CONFIGURED 8192\n"), None, {},
         "not a power of two up to 4096"),
        ("invalid value 0", "bound.c", "bound", header("#define LIB_ALLOC_ALIGNMENT_CONFIGURED 0\n"), None, {},
         "not an integer constant expression"),
        ("mechanisms disagree (the unit redefines the constant)", "redefined.c", "redefined", valid, None, {},
         "extraction mechanisms disagree"),
        ("incorrect target", "bound.c", "bound", valid, None, {"target": OTHER_TARGET},
         "configured for another target"),
    ]
    for label, fixture, function, text, substitute, changes, reason in cases:
        roots = configured(label.replace(" ", "_").replace("(", "").replace(")", ""), text, substitute)
        run_both(label, fixture, function, rows(function, {"derived": spec(sha(text), **changes)}), roots,
                 "unsupported", reason)

    # Insufficient alignment: bound to 4, then rejected (the record needs 8).
    text4 = header("#define LIB_ALLOC_ALIGNMENT_CONFIGURED 4\n")
    run_both("insufficient alignment (4)", "bound.c", "bound", rows("bound", {"derived": spec(sha(text4))}),
             configured("config4", text4), "rejected")

    # Identity: the contract pins the 8-byte configuration.
    text16 = header("#define LIB_ALLOC_ALIGNMENT_CONFIGURED 16\n")
    pinned = rows("bound", {"derived": spec(sha(valid))})
    run_both("configuration mismatch (16 configured, 8 pinned)", "bound.c", "bound", pinned,
             configured("config16", text16), "unsupported", "differs from its recorded identity")
    run_both("header substitution (an earlier include root)", "bound.c", "bound", pinned,
             configured("substituted", valid, substitute=header("/* substitute */\n" + CONFIG[8])), "unsupported",
             "differs from its recorded identity")
    run_both("changed header contents", "bound.c", "bound", pinned,
             configured("changed", header("/* edited */\n" + CONFIG[8])), "unsupported", "differs from its recorded identity")

    # Malformed specifications.
    run_both("malformed: no provenance", "bound.c", "bound",
             rows("bound", {"derived": {k: v for k, v in spec(sha(valid)).items() if k != "provenance"}}), roots8,
             "unsupported", "malformed derived alignment contract")
    run_both("malformed: extra numeric key beside the derivation", "bound.c", "bound",
             rows("bound", {"derived": spec(sha(valid)), "value": 8}), roots8, "unsupported",
             "malformed derived alignment contract")

    # Unbound literal substituted for the derivation: literal semantics are preserved,
    # but the receipt carries no binding, so it cannot stand for the published constant.
    p, n, _, _, _ = run_both("unbound literal 8 substituted", "bound.c", "bound", rows("bound", 8), roots8, "native_verified")
    record("unbound literal: no binding provenance in either receipt",
           "alignment_binding" not in p and "alignment_binding" not in n)

    # The native qualification build skews one mechanism: refused.
    path = work / "skew.json"
    path.write_text(json.dumps(rows("bound", {"derived": spec(sha(valid))})))
    inc = sum((["-I", str(i)] for i in [*roots8, HERE / "include", TYPED / "include"]), [])
    skew = subprocess.run([str(opts.crust_fault), "verify", "--function", "bound", "--contracts", str(path), *inc,
                           str(HERE / "fixtures/bound.c")], capture_output=True, text=True,
                          env={**os.environ, "CRUST_FAULT_BINDING_SKEW": "1"}, timeout=900)
    s = json.loads(skew.stdout)
    record("mechanisms disagree (native qualification build skews the constant expression)",
           s.get("status") == "unsupported" and "extraction mechanisms disagree" in s.get("reason", ""), s.get("reason"))

    # Coordinated contract and graph corruption: the contract and the graph both claim 16,
    # with a binding record forged to 16 (or truthful at 8). Both correspondence checkers
    # must refuse, with identical traces.
    includes = [*roots8, HERE / "include", TYPED / "include"]
    source = (HERE / "fixtures/bound.c").resolve()
    corrupt = [normalize(r) for r in rows("bound", 16)]
    tx = Translation(opts.clang, [source], [str(i) for i in includes], [], [], scoped_admission=True)
    try:
        ast, deps = tx.parse(source, opts.audit, ["bound"], function_contracts=json.dumps(corrupt).encode(),
                             literal_array_bounds=True, layout_operands=True, resource_operands=True)
        ir = tx.lowered["bound"]["ir"]
        header_path = next(d for d in deps if d.endswith("/lib/alloc_config.h"))
        truthful = {"function": "pool_alloc", "constant": "LIB_ALLOC_ALIGNMENT", "value": 8, "include": "lib/allocator.h",
                    "configuration_header": {"path": header_path, "sha256": tx.files[header_path]}, "target": TARGET,
                    "configuration_sha256": "x", "mechanisms": {"preprocessor": 8, "constant_expression": 8},
                    "provenance": PROVENANCE}
        for label, binding, expected in (
                ("forged binding value 16", dict(truthful, value=16), "alignment binding constant differs"),
                ("truthful binding 8, contract and graph 16", truthful, "declared acquisition alignment differs")):
            trace = {}
            try:
                correspond(ast, source, source.read_bytes(), "bound", ir, corrupt, tx.files[str(source)],
                           sizes=lambda t: tx.type_sizes(source, [t])[t],
                           records=lambda tag, d=(): record_layout(tx, source, ast, tag, d),
                           containers=lambda r, nm, d, o, a=None: container_layout(tx, source, r, nm, d, o, a),
                           trace=trace, binding=[binding], macros=lambda: macro_table(tx.unit_macros(source)),
                           dependencies={d: tx.files[d] for d in deps if d in tx.files})
            except Exception:
                pass
            files = {"graph": work / "corrupt.ir", "rows": work / "corrupt.json", "binding": work / "binding.json"}
            files["graph"].write_text(ir)
            files["rows"].write_text(json.dumps(rows("bound", 16)))
            files["binding"].write_text(json.dumps([binding]))
            na = subprocess.run([str(opts.crust), "correspond", "--function", "bound", "--contracts", str(files["rows"]),
                                 "--graph", str(files["graph"]), "--alignment-binding", str(files["binding"]),
                                 *sum((["-I", str(i)] for i in includes), []), str(source)],
                                capture_output=True, text=True, timeout=900)
            native = json.loads(na.stdout).get("trace", {})
            same = all(json.loads(json.dumps(trace.get(k))) == native.get(k) for k in ("needs", "refused", "result"))
            record(f"coordinated corruption ({label}): both correspondence checkers refuse, identically",
                   same and expected in (native.get("refused") or ""), {"refused": native.get("refused"), "same": same})
    finally:
        tx.close()

if failures:
    raise SystemExit(f"{len(failures)} derived-alignment checks failed")
print("derived alignment: the native and reference routes agree on every binding and control")
