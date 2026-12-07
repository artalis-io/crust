"""N2: the native configured route against the qualified Python route.

Each configured fixture is verified by both routes: the native `crust verify`
(or `crust compose`) and the qualified `crust-contracts` (Python, audit plugin,
crust-ir, Lean replay). The two are compared on every shared level:

- the normalised contracts (`function_effects.normalize` versus the native
  port);
- the effective compiler configuration (profile flags, include, absent and
  system directories, target);
- source and dependency identities, and the production-token digest;
- the generated graph and its trust lines;
- the kernel verdict, and the error classification
  (`verified_with_trust` ↔ `native_checked`, `rejected` ↔ `rejected`,
  `unsupported` ↔ `unsupported`);
- the trusted premises and guarantees;
- composition reports (native `crust compose` versus `crust-ir --compose` on
  the graphs the qualified route lowered).

Differences that come from the intentionally different assurance level are
explicit and narrow:

- The native route performs no independent source correspondence and no Lean
  replay. Its status is `native_checked` and its receipt says so.
- A consumed-record provider's `requires` is rendered as E1–E7 text by the
  qualified route, after its independent `entry_premises` check. The native
  route records the raw lowering premises, which are compared with the
  qualified route's lowering trust lines.
- The qualified route pins an external driver binary. The native route
  establishes the in-process compiler's identity instead.
- An out-of-scope contract (typed memory, inspection, standalone) is refused
  natively before compilation.

Adversarial controls, native only, must never yield `native_checked`:
malformed configuration, prohibited flags, missing or malformed contracts,
incorrect function selection, compiler identity mismatch, dependency changes,
and infrastructure failures. Not production evidence.
"""
import argparse
import json
import platform
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("crust", "driver", "kernel", "lean", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--clang", required=True, type=Path)
cli.add_argument("--audit", required=True, type=Path)
opts = cli.parse_args()
CLANG, AUDIT = opts.clang, opts.audit
root = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(root / "src/contracts"), str(root / "src/admission"),
                str(root / "tests/contracts/exported_records")]
from function_effects import normalize  # noqa: E402
from compose_compare import compare as compare_exits  # noqa: E402

typed = root / "tests/contracts/typed_instances"
records = root / "tests/contracts/exported_records"
interfaces = json.loads((typed / "interfaces.json").read_text())
ALIGN = {"pool": 16, "arena": 8}
QUERY = {"pool": "pool_valid", "arena": "arena_valid"}
POOL = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
            descriptor="alloc", owned="data", extent="cap")
FIXED = dict(POOL, discarded=[1, 2], input=-1)
ARENA = dict(allocator=0, discarded=[], input=1, container="arena_buf", first_member="base", alignment=8,
             descriptor="arena", owned="bytes", extent="size")
POOL_IN = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
               nullable=True, extent="cap")
ARENA_IN = dict(container="arena_buf", first_member="base", alignment=8, descriptor="arena", owned="bytes",
                nullable=True, extent="size")


def base_rows(interface, alignment="default"):
    rows = json.loads(json.dumps(interfaces[interface]))
    acquire, = [r for r in rows if r["effect"] == "allocator_acquire"]
    alignment = ALIGN[interface] if alignment == "default" else alignment
    if alignment is None:
        acquire["parameter"].pop("alignment", None)
    else:
        acquire["parameter"]["alignment"] = alignment
    return rows


def instance_rows(name, interface, formals, alignment="default"):
    return base_rows(interface, alignment) + [{"function": name, "linkage": "external", "effect": "scalar_function",
                                               "evidence": "definition",
                                               "parameter": [{"allocator": i} for i in range(formals)]}]


def factory_rows(name, interface, spec, alignment="default"):
    return base_rows(interface, alignment) + [
        {"function": QUERY[interface], "linkage": "internal", "effect": "descriptor_query", "evidence": "definition",
         "parameter": {"descriptor": 0}},
        {"function": name, "linkage": "external", "effect": "exported_record", "evidence": "definition", "parameter": spec}]


def provider_rows(name, interface, entry):
    return base_rows(interface) + [{"function": name, "linkage": "external", "evidence": "definition",
                                    "permissions": [{"parameter": 0, "permission": "owned"}],
                                    "effects": [{"consume": 0}], "result": {"void": True}, "entry": entry}]


TYPED_INC = [typed / "include"]
RECORD_INC = [records / "include", typed / "include"]
CASES = []  # (label, source, function, rows, includes)
for name, (interface, formals) in {
        "pool_mixed": ("pool", 1), "pool_pointer": ("pool", 1), "pool_siblings": ("pool", 1), "pool_reacquire": ("pool", 1),
        "two_pools": ("pool", 2), "arena_mixed": ("arena", 1), "arena_pointer": ("arena", 1),
        "uninitialized_read": ("pool", 1), "read_after_release": ("pool", 1), "stale_reacquire": ("pool", 1),
        "wrong_instance": ("pool", 2), "wrong_size": ("pool", 1), "short_extent": ("pool", 1), "two_records": ("pool", 1)}.items():
    CASES.append((f"instance {name}", typed / "fixtures" / f"{name}.c", name, instance_rows(name, interface, formals), TYPED_INC))
CASES.append(("instance no_alignment", typed / "fixtures/no_alignment.c", "no_alignment",
              instance_rows("no_alignment", "pool", 1, None), TYPED_INC))
CASES.append(("instance weak_alignment", typed / "fixtures/weak_alignment.c", "weak_alignment",
              instance_rows("weak_alignment", "pool", 1, 4), TYPED_INC))
for name, (interface, spec) in {
        "pool_factory": ("pool", POOL), "arena_factory": ("arena", ARENA), "pool_fixed": ("pool", FIXED),
        "leak_partial": ("pool", POOL), "wrong_cleanup_size": ("pool", POOL), "unchecked_limit": ("pool", POOL),
        "zero_capacity": ("pool", POOL), "cap_from_limit": ("pool", POOL), "cap_constant": ("pool", POOL),
        "reassigned_size": ("pool", POOL), "cap_before_data": ("pool", POOL), "descriptor_unset": ("pool", POOL),
        "child_extracted": ("pool", POOL), "null_after_success": ("pool", POOL), "convert_discarded": ("pool", POOL),
        "null_callback": ("pool", POOL), "capacity_read": ("pool", POOL), "no_validity_check": ("pool", POOL),
        "validity_voided": ("pool", POOL)}.items():
    CASES.append((f"factory {name}", records / "fixtures" / f"{name}.c", name, factory_rows(name, interface, spec), RECORD_INC))
CASES += [
    ("factory extent member substituted", records / "fixtures/pool_factory.c", "pool_factory",
     factory_rows("pool_factory", "pool", dict(POOL, extent="max_size")), RECORD_INC),
    ("factory owned member substituted", records / "fixtures/pool_factory.c", "pool_factory",
     factory_rows("pool_factory", "pool", dict(POOL, owned="alloc")), RECORD_INC),
    ("factory exit alignment above the guarantee", records / "fixtures/arena_factory.c", "arena_factory",
     factory_rows("arena_factory", "arena", dict(ARENA, alignment=16)), RECORD_INC),
    ("factory without a declared alignment", records / "fixtures/pool_factory.c", "pool_factory",
     factory_rows("pool_factory", "pool", POOL, None), RECORD_INC),
    ("factory pool_pair_make", records / "fixtures/pool_pair.c", "pool_pair_make",
     factory_rows("pool_pair_make", "pool", POOL), RECORD_INC),
    ("factory arena_pair_make", records / "fixtures/arena_pair.c", "arena_pair_make",
     factory_rows("arena_pair_make", "arena", ARENA), RECORD_INC),
]
for name, interface, entry, source in (
        ("pool_dispose", "pool", POOL_IN, "pool_dispose"), ("arena_dispose", "arena", ARENA_IN, "arena_dispose"),
        ("pool_dispose_len", "pool", dict(POOL_IN, extent="len"), "pool_dispose_len"),
        ("pool_twin", "pool", POOL_IN, "pool_twin"), ("pool_inspect", "pool", POOL_IN, "pool_inspect"),
        ("pool_pair_dispose", "pool", POOL_IN, "pool_pair"), ("arena_pair_dispose", "arena", ARENA_IN, "arena_pair"),
        ("pool_pair_dispose_len", "pool", dict(POOL_IN, extent="len"), "pool_pair")):
    CASES.append((f"provider {name}", records / "fixtures" / f"{source}.c", name, provider_rows(name, interface, entry), RECORD_INC))
COMPOSE = [("pool pair", records / "fixtures/pool_pair.c", "pool_pair_make", "pool_pair_dispose", "pool", POOL, POOL_IN),
           ("arena pair", records / "fixtures/arena_pair.c", "arena_pair_make", "arena_pair_dispose", "arena", ARENA, ARENA_IN),
           ("pool pair, len consumer", records / "fixtures/pool_pair.c", "pool_pair_make", "pool_pair_dispose_len", "pool",
            POOL, dict(POOL_IN, extent="len"))]


def run_native(args, env=None):
    run = subprocess.run([str(opts.crust), *map(str, args)], capture_output=True, text=True, timeout=600, env=env)
    try:
        return json.loads(run.stdout), run.returncode
    except ValueError:
        return {"status": "<no receipt>", "stderr": run.stderr[-400:]}, run.returncode


def native_verify(work, function, rows, source, includes, extra=()):
    path = Path(work) / f"{function}.native.json"
    path.write_text(json.dumps(rows))
    args = ["verify", "--function", function, "--contracts", path]
    for i in includes:
        args += ["-I", i]
    return run_native([*args, *extra, source])


def python_verify(work, function, rows, source, includes):
    path = Path(work) / f"{function}.python.json"
    path.write_text(json.dumps(rows))
    args = [opts.driver, "--source", source, "--admit-function", function, "--contracts", path, "--lean", opts.lean]
    for i in includes:
        args += ["-I", i]
    run = subprocess.run(list(map(str, args)), capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1]), run.returncode
    except (ValueError, IndexError):
        return {"status": "<no receipt>", "stderr": run.stderr[-400:]}, run.returncode


STATUS = {"verified_with_trust": "native_checked", "rejected": "rejected", "unsupported": "unsupported"}


def compare(native, python, rows):
    """Problems at each shared level (empty: equivalent up to the explicit differences)."""
    problems = []
    if STATUS.get(python.get("status")) != native.get("status"):
        if not (native.get("status") == "unsupported" and "outside the native configured route" in native.get("reason", "")
                and python.get("status") in ("verified_provider", "unsupported")):
            problems.append(f"status Python {python.get('status')} / native {native.get('status')}")
    if native.get("normalized_contracts") is not None:
        expected = None
        try:
            expected = [normalize(r) for r in rows]
        except ValueError as error:
            problems.append(f"Python normalize refused: {error}")
        if expected is not None and expected != native["normalized_contracts"]:
            problems.append("normalised contracts differ")
    if python.get("profile") and native.get("profile"):
        p, n = python["profile"], native["profile"]
        for key in ("flags", "include_dirs", "absent_include_dirs", "target"):
            if p.get(key) != n.get(key):
                problems.append(f"profile {key}: Python {p.get(key)} / native {n.get(key)}")
        if p.get("system_dirs") != n.get("system_dirs"):
            problems.append(f"system dirs: Python {p.get('system_dirs')} / native {n.get('system_dirs')}")
    if python.get("dependencies") and native.get("dependencies") and python["dependencies"] != native["dependencies"]:
        only_p = sorted(set(python["dependencies"]) - set(native["dependencies"]))
        only_n = sorted(set(native["dependencies"]) - set(python["dependencies"]))
        changed = sorted(k for k in set(python["dependencies"]) & set(native["dependencies"])
                         if python["dependencies"][k] != native["dependencies"][k])
        problems.append(f"dependencies: only Python {only_p[:3]}, only native {only_n[:3]}, changed {changed[:3]}")
    if python.get("production_analysis_tokens_sha256") and native.get("production_analysis_tokens_sha256") and \
            python["production_analysis_tokens_sha256"] != native["production_analysis_tokens_sha256"]:
        problems.append("token digests differ")
    if python.get("lowering") and native.get("lowering"):
        if python["lowering"]["ir"] != native["lowering"]["ir"]:
            problems.append("graphs differ")
        if sorted(python["lowering"]["trust"]) != sorted(native["lowering"]["trust"]):
            problems.append("lowering trust lines differ")
    if python.get("status") == "verified_with_trust" and native.get("status") == "native_checked":
        if python.get("ownership") != native.get("ownership"):
            problems.append("kernel verdict differs")
        if python.get("ensures") != native.get("ensures"):
            problems.append("guarantees differ")
        if python.get("requires") != native.get("trusted_premises"):
            problems.append("trusted premises differ")
        if python.get("source_correspondence") != native.get("source_correspondence"):
            problems.append("source correspondence results differ")
    if python.get("status") == "rejected" and native.get("status") == "rejected":
        if python.get("reason", "").split()[:2] != native.get("reason", "").split()[:2]:
            problems.append(f"rejection Python '{python.get('reason', '')[:60]}' / native '{native.get('reason', '')[:60]}'")
    return problems


# Verdict differences attributable only to the absent independent source
# correspondence (N3): the qualified route's correspondence refuses these sources
# (no declared descriptor query dominates the acquisition), while the graph both
# routes lower is the same. Enumerated explicitly; any other difference fails.
# N3: empty. `no_validity_check` and `validity_voided` remain permanent controls and
# must now receive the qualified correspondence refusal natively (below).
CORRESPONDENCE_ONLY = {}
PERMANENT_CONTROLS = {"factory no_validity_check": "acquisition not preceded by the declared descriptor query",
                      "factory validity_voided": "acquisition not preceded by the declared descriptor query"}
def python_binding(work, source, producer, consumer, interface, out_spec, in_spec):
    """The qualified composition binding (composition_correspondence.check) of a same-unit pair."""
    from translation import Translation
    from record_members import container_layout
    from composition_correspondence import check as bind, _container
    sides = []
    try:
        for name, rows, flatten in ((producer, factory_rows(producer, interface, out_spec), True),
                                    (consumer, provider_rows(consumer, interface, in_spec), False)):
            contract = [normalize(r) for r in rows]
            tx = Translation(CLANG, [source],
                             [str(i) for i in RECORD_INC], [], [], scoped_admission=True)
            ast, _ = tx.parse(source, AUDIT, [name], function_contracts=json.dumps(contract).encode(),
                              literal_array_bounds=True, layout_operands=True, resource_operands=True)
            row, = [r for r in contract if r["function"] == name]
            record_, type_name = _container(ast, row["parameter"]["container"])
            acquire = [r for r in contract if r.get("effect") == "allocator_acquire"][0]
            decl = [d for d in ast["inner"] if d.get("kind") == "FunctionDecl" and d.get("name") == acquire["function"]][0]
            params = [c for c in decl.get("inner", []) if c["kind"] == "ParmVarDecl"]
            pointer = params[acquire["parameter"]["descriptor"]]["type"]["qualType"]
            by_name = {f["name"]: f for f in record_.get("inner", []) if f.get("kind") == "FieldDecl"}
            layout = container_layout(tx, source, record_, type_name, (pointer,), {by_name[row["parameter"]["owned"]]["id"]},
                                      ast if flatten else None)
            sides.append(dict(tx=tx, source=source, ast=ast, row=row, graph=tx.lowered[name]["ir"], layout=layout))
        return bind(*sides)
    except (ValueError, KeyError, IndexError, TypeError) as error:
        return "refused: " + str(error)
    finally:
        for side in sides:
            side["tx"].close()


results, failures = [], []


def record(label, ok, detail):
    results.append({"case": label, "ok": ok, **detail})
    print(f"{'ok  ' if ok else 'FAIL'} {label}: {json.dumps(detail)[:240]}")
    if not ok:
        failures.append(label)


with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    for label, source, function, rows, includes in CASES:
        native, n_code = native_verify(work, function, rows, source, includes)
        python, p_code = python_verify(work, function, rows, source, includes)
        problems = compare(native, python, rows)
        if label in CORRESPONDENCE_ONLY:
            expected = CORRESPONDENCE_ONLY[label]
            reference = native_verify(work, function, rows, source, includes)[0]
            if (python.get("status"), native.get("status")) == expected and \
                    "descriptor query" in python.get("reason", "") and reference.get("lowering") == native.get("lowering"):
                problems = [p for p in problems if not p.startswith("status ")]
                record(label, not problems, {"python": python.get("status"), "native": native.get("status"),
                                             "expected_difference": "independent source correspondence (N3): "
                                             + python.get("reason", "")[:90], "problems": problems})
                continue
            problems.append("expected correspondence-only difference not observed as enumerated")
        assurance = native.get("assurance", {})
        if native.get("status") == "native_checked" and (
                not assurance.get("source_correspondence", "").startswith("independent native source correspondence performed")
                or assurance.get("lean_replay") != "not performed" or
                not assurance.get("kernel", "").startswith("native kernel verification performed")):
            problems.append("native receipt does not state its assurance level")
        if label in PERMANENT_CONTROLS and not (python.get("status") == native.get("status") == "unsupported" and
                                                PERMANENT_CONTROLS[label] in python.get("reason", "") and
                                                PERMANENT_CONTROLS[label] in native.get("reason", "") and
                                                assurance.get("source_correspondence", "").endswith(": refused") and
                                                assurance.get("kernel") == "not performed"):
            problems.append("permanent discrepancy control not refused by both correspondences")
        record(label, not problems, {"python": python.get("status"), "native": native.get("status"),
                                     "problems": problems})

    for label, source, producer, consumer, interface, out_spec, in_spec in COMPOSE:
        rows = [r for r in factory_rows(producer, interface, out_spec)] + \
               [r for r in provider_rows(consumer, interface, in_spec) if r.get("function") == consumer]
        path = work / "compose.json"
        path.write_text(json.dumps(rows))
        native, _ = run_native(["compose", "--producer", producer, "--consumer", consumer, "--contracts", path,
                                *sum((["-I", i] for i in RECORD_INC), []), source])
        python_p, _ = python_verify(work, producer, factory_rows(producer, interface, out_spec), source, RECORD_INC)
        python_c, _ = python_verify(work, consumer, provider_rows(consumer, interface, in_spec), source, RECORD_INC)
        problems = []
        binding = python_binding(work, source, producer, consumer, interface, out_spec, in_spec)
        # A pair the composition binding refuses is refused before composition, in
        # both routes' order of checks: there is no native composition report, and the
        # binding refusal is compared below.
        refused_before_composition = isinstance(binding, str) and native.get("status") == "unsupported" and \
            "composition" not in native
        if python_p.get("lowering") and python_c.get("lowering") and not refused_before_composition:
            a, b = work / "p.ir", work / "c.ir"
            a.write_text(python_p["lowering"]["ir"])
            b.write_text(python_c["lowering"]["ir"])
            reference = subprocess.run([str(opts.kernel), "--compose", a, b], capture_output=True, text=True).stdout.splitlines()
            lines = [json.dumps(l) for l in native.get("composition", {}).get("report", [])]
            problem = compare_exits(lines, reference)
            if problem:
                problems.append(problem)
        elif native.get("status") == "native_checked":
            problems.append("native composed what the qualified route did not lower")
        if isinstance(binding, str):
            if not (native.get("status") == "unsupported" and native.get("reason") == binding[len("refused: "):]):
                problems.append(f"composition binding refusal differs: Python {binding} native {native.get('reason')}")
        elif native.get("status") == "native_checked" and binding != native.get("composition_binding"):
            problems.append(f"composition binding differs: Python {binding} native {native.get('composition_binding')}")
        record(f"compose {label}", not problems, {"native": native.get("status"), "problems": problems})

    # Adversarial controls (native only): never native_checked.
    good_rows = factory_rows("pool_factory", "pool", POOL)
    good = work / "good.json"
    good.write_text(json.dumps(good_rows))
    source = records / "fixtures/pool_factory.c"
    inc = sum((["-I", i] for i in RECORD_INC), [])

    def control(label, args, failure=None, env=None):
        receipt, code = run_native(args, env)
        ok = receipt.get("status") != "native_checked" and code != 0 and (failure is None or receipt.get("failure") == failure)
        record("control " + label, ok, {"status": receipt.get("status"), "failure": receipt.get("failure"),
                                         "reason": str(receipt.get("reason", ""))[:100], "exit": code})

    # Cross-unit composition (composition.py's cross-translation-unit and twin-container
    # pairs): `crust compose` takes one configured translation unit, so the pair is
    # refused; the qualified binding refuses it as cross-translation-unit.
    for consumer in ("pool_dispose", "pool_twin"):
        rows = factory_rows("pool_factory", "pool", POOL) + \
            [r for r in provider_rows(consumer, "pool", POOL_IN) if r.get("function") == consumer]
        cross = work / f"cross-{consumer}.json"
        cross.write_text(json.dumps(rows))
        control(f"cross-unit pair pool_factory -> {consumer}",
                ["compose", "--producer", "pool_factory", "--consumer", consumer, "--contracts", cross, *inc, source])
    control("unknown argument", ["verify", "--function", "pool_factory", "--contracts", good, "--bogus", source], "configuration")
    control("missing --function", ["verify", "--contracts", good, *inc, source], "configuration")
    control("missing value", ["verify", "--function", "pool_factory", "--contracts"], "configuration")
    control("prohibited flag -O2", ["verify", "--function", "pool_factory", "--contracts", good, "--cflag", "-O2", *inc, source], "configuration")
    control("prohibited flag -mcpu=native", ["verify", "--function", "pool_factory", "--contracts", good, "--cflag", "-mcpu=native", *inc, source], "configuration")
    control("reserved macro", ["verify", "--function", "pool_factory", "--contracts", good, "-D", "CRUST_ANALYSIS=1", *inc, source], "configuration")
    control("foreign target", ["verify", "--function", "pool_factory", "--contracts", good, "--target", "x86_64-pc-linux-gnu", *inc, source], "configuration")
    control("missing contracts file", ["verify", "--function", "pool_factory", "--contracts", work / "absent.json", *inc, source], "configuration")
    (work / "bad.json").write_text("[{")
    control("malformed contracts", ["verify", "--function", "pool_factory", "--contracts", work / "bad.json", *inc, source])
    (work / "float.json").write_text(json.dumps(good_rows).replace('"alignment": 16', '"alignment": 16.0'))
    control("non-integer contract number", ["verify", "--function", "pool_factory", "--contracts", work / "float.json", *inc, source])
    (work / "big.json").write_text(" " * 70000 + json.dumps(good_rows))
    control("oversized contracts", ["verify", "--function", "pool_factory", "--contracts", work / "big.json", *inc, source], "configuration")
    control("function absent from the source", ["verify", "--function", "pool_absent", "--contracts", good, *inc, source], "configuration")
    control("function without its contract", ["verify", "--function", "pool_valid", "--contracts", good, *inc, source], "configuration")
    control("selected function differs from the contract's definition", ["verify", "--function", "arena_factory",
            "--contracts", good, *inc, records / "fixtures/arena_factory.c"], "configuration")
    inspection = work / "inspect.json"
    inspection.write_text(json.dumps(base_rows("pool") + [{"function": "pool_factory", "linkage": "external", "evidence": "definition",
        "permissions": [{"parameter": 0, "permission": "nullable_shared"}], "effects": [],
        "result": {"member_of": 0, "member": "len", "on_null": 0}}]))
    control("contract outside the native route (inspection)", ["verify", "--function", "pool_factory", "--contracts",
                                                                inspection, *inc, source], "configuration")
    # Compiler identity mismatch: a copy whose build-time identity record differs,
    # for libclang-cpp (a digest) and for LLVM (a digest, or "static" where LLVM is
    # linked statically, as with the Linux release archives).
    for header in ("crust.h",):
        if (opts.crust.parent / header).exists():
            shutil.copy(opts.crust.parent / header, work / header)
    for component, marker, edit in (("libclang-cpp", b"crust-expected-clang-cpp:", lambda v: b"0" * 64),
                                    ("libllvm", b"crust-expected-llvm:", lambda v: bytes([v[0] ^ 0x01]) + v[1:])):
        patched = work / f"crust-patched-{component}"
        data = opts.crust.read_bytes()
        at = data.index(marker) + len(marker)
        end = data.index(b"\0", at)
        value = data[at:end]
        replacement = edit(value)[:len(value)].ljust(len(value), b"0")
        patched.write_bytes(data[:at] + replacement + data[end:])
        patched.chmod(0o755)
        if platform.system() == "Darwin":  # an edited Mach-O must be re-signed to run
            subprocess.run(["codesign", "-f", "-s", "-", str(patched)], capture_output=True)
        run = subprocess.run([str(patched), "verify", "--function", "pool_factory", "--contracts", str(good),
                              *map(str, inc), str(source)], capture_output=True, text=True, timeout=600)
        receipt = json.loads(run.stdout) if run.stdout.strip().startswith("{") else {"status": "<none>"}
        record(f"control compiler identity mismatch ({component})",
               receipt.get("status") != "native_checked" and receipt.get("failure") == "infrastructure" and
               "identity" in receipt.get("reason", "") and component in receipt.get("reason", ""),
               {"status": receipt.get("status"), "reason": receipt.get("reason", "")[:120]})
    # Dependency changes: a modified header changes the recorded identity; a header
    # outside the configured roots, or a non-header include, is refused.
    copy = work / "copy"
    shutil.copytree(records / "include", copy / "include")
    shutil.copytree(typed / "include", copy / "typed")
    shutil.copy(source, copy / "pool_factory.c")
    first, _ = native_verify(work, "pool_factory", good_rows, copy / "pool_factory.c", [copy / "include", copy / "typed"])
    with open(copy / "typed" / "pool.h", "a") as f:
        f.write("\n/* changed */\n")
    second, _ = native_verify(work, "pool_factory", good_rows, copy / "pool_factory.c", [copy / "include", copy / "typed"])
    changed = [k for k in first.get("dependencies", {}) if first["dependencies"][k] != second.get("dependencies", {}).get(k)]
    record("control dependency change recorded", first.get("status") == "native_checked" and len(changed) == 1 and
           changed[0].endswith("pool.h"), {"changed": changed})
    (copy / "outside.h").write_text("int outside_value;\n")
    (copy / "pool_factory_outside.c").write_text('#include "' + str(copy / "outside.h") + '"\n' + (copy / "pool_factory.c").read_text())
    control("header outside the configured roots", ["verify", "--function", "pool_factory", "--contracts", good, "-I",
                                                    copy / "include", "-I", copy / "typed", copy / "pool_factory_outside.c"])
    (copy / "include" / "part.c").write_text("int part_value;\n")
    (copy / "pool_factory_c.c").write_text('#include "part.c"\n' + (copy / "pool_factory.c").read_text())
    control("non-header include", ["verify", "--function", "pool_factory", "--contracts", good, "-I", copy / "include",
                                   "-I", copy / "typed", copy / "pool_factory_c.c"])
    # Infrastructure failures.
    unreadable = copy / "unreadable.c"
    shutil.copy(source, unreadable)
    unreadable.chmod(0)
    control("unreadable source", ["verify", "--function", "pool_factory", "--contracts", good, *inc, unreadable])
    unreadable.chmod(stat.S_IRUSR | stat.S_IWUSR)
    # The environment is fixed: an injected include path changes nothing.
    env = dict(os.environ, CPATH=str(copy / "include"), C_INCLUDE_PATH=str(copy), SDKROOT="/nonexistent")
    injected, _ = run_native(["verify", "--function", "pool_factory", "--contracts", good, *inc, source], env)
    plain, _ = run_native(["verify", "--function", "pool_factory", "--contracts", good, *inc, source])
    record("control injected compiler environment ignored", injected.get("status") == "native_checked" and
           injected.get("lowering") == plain.get("lowering") and injected.get("dependencies") == plain.get("dependencies"), {})

opts.results.mkdir(parents=True, exist_ok=True)
(opts.results / "native_route.json").write_text(json.dumps({"cases": results, "failures": failures}, indent=1))
if failures:
    raise SystemExit(f"{len(failures)} native configured route checks failed: " + ", ".join(failures))
print(f"{len(results)} native configured route checks: the native route agrees with the qualified route "
      "at every shared level, and no control yields native_checked")
