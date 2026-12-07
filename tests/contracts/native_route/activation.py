"""Activation controls: `native_verified` is issued only when every required phase completed.

Permanent controls showing that `native_verified` cannot be emitted after:

- compiler identity failure: copies whose recorded `libclang-cpp` or LLVM
  identity differs;
- unsupported source constructs (a loop, `switch`, `goto`);
- failed source correspondence: `no_validity_check` and `validity_voided`;
- semantic rejection (a factory leak, a wrong release size);
- failed composition binding (a consumer naming another extent member);
- infrastructure failure (missing and malformed contracts);
- an omitted required phase. The qualification-only `crust-fault` executable
  omits recording one phase, named by `CRUST_FAULT_OMIT_PHASE`; each required
  phase of `verify` and of `compose` is omitted in turn. The result must be
  `unsupported` (internal), naming that phase.

Missing and corrupted compiler dependencies (libraries and builtin headers) are
controlled in `platform/standalone-native-route`, where they can be removed or
replaced: in a Linux container image and a macOS sandbox.

**Positive controls:**

- `crust` and `crust-fault` with nothing omitted issue `native_verified` for
  a factory and for a same-unit pair.
- Every `native_verified` receipt has the complete phase ledger,
  `lean_replay: {performed: false}` and its verdict scope.

**Assurance accuracy.** Every receipt's assurance statements must agree with
its phase ledger:

- the kernel is "not performed" when no kernel phase ran;
- the correspondence is "performed: refused" when it refused;
- a `native_verified` receipt states that each phase was performed.
"""
import argparse
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--crust", required=True, type=Path)
cli.add_argument("--crust-fault", required=True, type=Path)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import route_cases as rc  # noqa: E402

VERIFY = ["configuration", "compiler_identity", "source_snapshot", "admission_and_lowering", "source_correspondence",
          "kernel"]
COMPOSE = VERIFY + ["composition_binding", "composition"]
failures = []


def record(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:260] if detail is not None else ''}")
    if not ok:
        failures.append(label)


def consistent(r, composing=False, omitted=None):
    """The assurance statements agree with the phase ledger. A phase deliberately
    omitted from the ledger by crust-fault did run; it is counted as run here."""
    phases = {k for k, v in (r.get("phases") or {}).items() if v == "completed"} | ({omitted} if omitted else set())
    a = r.get("assurance", {})
    problems = []
    if r.get("status") == "native_verified":
        if phases != set(COMPOSE if composing else VERIFY):
            problems.append(f"ledger {sorted(phases)}")
        if r.get("lean_replay") != {"performed": False} or a.get("lean_replay") != "not performed":
            problems.append("lean replay statement")
        if not a.get("kernel", "").startswith("native kernel verification performed"):
            problems.append("kernel statement")
        if not a.get("source_correspondence", "").startswith("independent native source correspondence performed") \
                or a.get("source_correspondence", "").endswith("refused"):
            problems.append("correspondence statement")
        if not r.get("verdict", {}).get("kind") or "complete production lifecycle" not in \
                r.get("verdict", {}).get("not_established", []):
            problems.append("verdict scope")
    else:
        if "native_verified" in str(r.get("evidence_class", "")):
            problems.append("evidence class of a refusal names native_verified")
        if "lean_replay" in r and r["lean_replay"] != {"performed": False}:
            problems.append("lean replay statement")
        if "kernel" not in phases and r.get("status") == "unsupported" and \
                a.get("kernel") not in ("not performed", "native kernel verification performed"):
            problems.append("kernel statement")
        if a.get("kernel") == "native kernel verification performed" and "source_correspondence" not in phases:
            problems.append("kernel performed without a completed correspondence")
        if a.get("source_correspondence", "").endswith(": refused") and "source_correspondence" in phases:
            problems.append("correspondence both refused and completed")
    return problems


def run(binary, args, env=None):
    env = {**os.environ, **(env or {})}
    out = subprocess.run([str(binary), *map(str, args)], capture_output=True, text=True, timeout=900, env=env)
    try:
        return json.loads(out.stdout)
    except ValueError:
        return {"status": None, "stderr": out.stderr[-200:]}


def control(label, binary, args, expect=None, failure=None, composing=False, env=None):
    r = run(binary, args, env)
    problems = consistent(r, composing, (env or {}).get("CRUST_FAULT_OMIT_PHASE"))
    ok = r.get("status") != "native_verified" and not problems and (expect is None or r.get("status") == expect) \
        and (failure is None or r.get("failure") == failure)
    record(label, ok, {"status": r.get("status"), "failure": r.get("failure"), "reason": (r.get("reason") or "")[:120],
                       "assurance": problems or "consistent"})
    return r


with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    inc = sum((["-I", i] for i in rc.RECORD_INC), [])
    tinc = sum((["-I", i] for i in rc.TYPED_INC), [])

    def contracts(name, rows):
        path = work / f"{name}.json"
        path.write_text(json.dumps(rows))
        return path

    factory = ["verify", "--function", "pool_factory", "--contracts",
               contracts("pool_factory", rc.factory_rows("pool_factory", "pool", rc.POOL)), *inc,
               rc.records / "fixtures/pool_factory.c"]
    pair_rows = rc.factory_rows("pool_pair_make", "pool", rc.POOL) + \
        [r for r in rc.provider_rows("pool_pair_dispose", "pool", rc.POOL_IN) if r.get("function") == "pool_pair_dispose"]
    pair = ["compose", "--producer", "pool_pair_make", "--consumer", "pool_pair_dispose", "--contracts",
            contracts("pair", pair_rows), *inc, rc.records / "fixtures/pool_pair.c"]

    # Positive controls.
    for label, binary, args, composing in (("crust verify", opts.crust, factory, False),
                                           ("crust compose", opts.crust, pair, True),
                                           ("crust-fault verify, nothing omitted", opts.crust_fault, factory, False),
                                           ("crust-fault compose, nothing omitted", opts.crust_fault, pair, True)):
        r = run(binary, args)
        problems = consistent(r, composing)
        record(f"positive: {label} issues native_verified with the complete ledger",
               r.get("status") == "native_verified" and not problems, problems or r.get("phases"))

    # Compiler identity failure.
    data = opts.crust.read_bytes()
    for component, marker, edit in (("libclang-cpp", b"crust-expected-clang-cpp:", lambda v: b"0" * 64),
                                    ("libllvm", b"crust-expected-llvm:", lambda v: bytes([v[0] ^ 1]) + v[1:])):
        at = data.index(marker) + len(marker)
        end = data.index(b"\0", at)
        value = data[at:end]
        patched = opts.crust.parent / f"crust-activation-patched-{component}"
        patched.write_bytes(data[:at] + edit(value)[:len(value)].ljust(len(value), b"0") + data[end:])
        patched.chmod(0o755)
        if platform.system() == "Darwin":
            subprocess.run(["codesign", "-f", "-s", "-", str(patched)], capture_output=True)
        try:
            control(f"compiler identity failure ({component})", patched, factory, "unsupported", "infrastructure")
        finally:
            patched.unlink(missing_ok=True)

    # Unsupported source constructs.
    adversarial = ROOT / "tests/contracts/native_correspondence/fixtures/adversarial.c"
    for function in ("loop", "branch_switch", "jump"):
        rows = rc.base_rows("pool") + [{"function": function, "linkage": "external", "effect": "scalar_function",
                                        "evidence": "definition", "parameter": [{"allocator": 0}]}]
        control(f"unsupported source construct ({function})", opts.crust,
                ["verify", "--function", function, "--contracts", contracts(function, rows), *tinc, adversarial],
                "unsupported")

    # Failed source correspondence.
    for name in ("no_validity_check", "validity_voided"):
        r = control(f"failed source correspondence ({name})", opts.crust,
                    ["verify", "--function", name, "--contracts", contracts(name, rc.factory_rows(name, "pool", rc.POOL)),
                     *inc, rc.records / "fixtures" / f"{name}.c"], "unsupported")
        record(f"failed source correspondence ({name}): the kernel was not performed",
               r.get("assurance", {}).get("kernel") == "not performed" and "kernel" not in (r.get("phases") or {}))

    # Semantic rejection.
    control("semantic rejection (factory leak_partial)", opts.crust,
            ["verify", "--function", "leak_partial", "--contracts",
             contracts("leak_partial", rc.factory_rows("leak_partial", "pool", rc.POOL)), *inc,
             rc.records / "fixtures/leak_partial.c"], "rejected")
    control("semantic rejection (instance wrong_size)", opts.crust,
            ["verify", "--function", "wrong_size", "--contracts",
             contracts("wrong_size", rc.instance_rows("wrong_size", "pool", 1)), *tinc,
             rc.typed / "fixtures/wrong_size.c"], "rejected")

    # Failed composition binding.
    len_rows = rc.factory_rows("pool_pair_make", "pool", rc.POOL) + \
        [r for r in rc.provider_rows("pool_pair_dispose_len", "pool", dict(rc.POOL_IN, extent="len"))
         if r.get("function") == "pool_pair_dispose_len"]
    r = control("failed composition binding (consumer extent member differs)", opts.crust,
                ["compose", "--producer", "pool_pair_make", "--consumer", "pool_pair_dispose_len", "--contracts",
                 contracts("len", len_rows), *inc, rc.records / "fixtures/pool_pair.c"], "unsupported", composing=True)
    record("failed composition binding: neither the kernel nor the composition was performed",
           r.get("assurance", {}).get("kernel") == "not performed" and
           r.get("assurance", {}).get("composition") == "not performed")

    # Infrastructure failures.
    control("infrastructure failure (missing contracts)", opts.crust,
            ["verify", "--function", "pool_factory", "--contracts", work / "absent.json", *inc,
             rc.records / "fixtures/pool_factory.c"], "unsupported")
    bad = work / "malformed.json"
    bad.write_text("{")
    control("infrastructure failure (malformed contracts)", opts.crust,
            ["verify", "--function", "pool_factory", "--contracts", bad, *inc, rc.records / "fixtures/pool_factory.c"],
            "unsupported")

    # Omitted required phases (internal failure).
    for label, args, phases, composing in (("verify", factory, VERIFY, False), ("compose", pair, COMPOSE, True)):
        for phase in phases:
            r = control(f"omitted phase {phase} ({label})", opts.crust_fault, args, "unsupported", "internal",
                        composing, env={"CRUST_FAULT_OMIT_PHASE": phase})
            record(f"omitted phase {phase} ({label}): the refusal names it",
                   phase in (r.get("reason") or "") and phase not in (r.get("phases") or {}))

    # The production executable has no fault-injection hook.
    r = run(opts.crust, factory, {"CRUST_FAULT_OMIT_PHASE": "kernel"})
    record("the production executable ignores the fault-injection variable", r.get("status") == "native_verified",
           r.get("status"))
    record("the fault-injection hook is absent from the production executable",
           b"CRUST_FAULT_OMIT_PHASE" not in opts.crust.read_bytes() and
           b"CRUST_FAULT_OMIT_PHASE" in opts.crust_fault.read_bytes())

if failures:
    raise SystemExit(f"{len(failures)} activation controls failed")
print("native_verified is issued only when every required phase completed; no control yields it")
