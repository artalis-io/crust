"""Checked provider composition qualification (producer exit -> consumer entry).

Synthetic factories (producers) and consumed-record providers (consumers) over the
two synthetic allocator interfaces. For each pair:

  * both functions are verified by the configured driver (native kernel and Lean);
  * Lean `compose-run` checks the producer and, at every successful exit, transports
    the actual exit state into the consumer's slot and declaration space and checks
    the consumer from it (`checkComposition`);
  * source binding (`composition_correspondence`) checks that both functions are in
    one configured translation unit and that both contracts and both graphs
    designate the same container declaration and members. Cross-translation-unit
    pairs, including a structurally identical container declared separately, are
    refused as unsupported.

Composition is checked by the native kernel (`crust-ir --compose`) and by Lean
(`checkComposition`), and the two are compared at every producer exit
(`composition_engine`). Each provider is verified by the native kernel and Lean
(`provider_verification`).

Graph-level controls then corrupt one side, or both coordinately, and require the
expected refusal. Nothing here is production evidence, and composition is abstract:
it is not a verified C call sequence, dispatch or lifecycle.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "driver", "kernel", "lean", "modules", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
opts = cli.parse_args()
here = Path(__file__).resolve().parent
root = here.parents[2]
shared = root / "tests/contracts/typed_instances"
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from record_members import container_layout  # noqa: E402
from composition_correspondence import check  # noqa: E402
sys.path.insert(0, str(here))
from compose_compare import compare as compare_exits  # noqa: E402

interfaces = json.loads((shared / "interfaces.json").read_text())
opts.results.mkdir(parents=True, exist_ok=True)
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
QUERY = {"pool": "pool_valid", "arena": "arena_valid"}
ENGINE = "native crust-ir --compose and Lean checkComposition, compared at every exit"
DIFFERENTIAL = []
ALIGN = {"pool": 16, "arena": 8}
POOL_OUT = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
                descriptor="alloc", owned="data", extent="cap")
POOL_FIXED_OUT = dict(POOL_OUT, discarded=[1, 2], input=-1)
ARENA_OUT = dict(allocator=0, discarded=[], input=1, container="arena_buf", first_member="base", alignment=8,
                 descriptor="arena", owned="bytes", extent="size")
POOL_IN = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
               nullable=True, extent="cap")
ARENA_IN = dict(container="arena_buf", first_member="base", alignment=8, descriptor="arena", owned="bytes",
                nullable=True, extent="size")


def rows(interface, name, producer_spec=None, consumer_spec=None):
    out = json.loads(json.dumps(interfaces[interface]))
    acquire, = [r for r in out if r["effect"] == "allocator_acquire"]
    acquire["parameter"]["alignment"] = ALIGN[interface]
    if producer_spec is not None:
        out.append({"function": QUERY[interface], "linkage": "internal", "effect": "descriptor_query",
                    "evidence": "definition", "parameter": {"descriptor": 0}})
        out.append({"function": name, "linkage": "external", "effect": "exported_record", "evidence": "definition",
                    "parameter": producer_spec})
    else:
        out.append({"function": name, "linkage": "external", "evidence": "definition",
                    "permissions": [{"parameter": 0, "permission": "owned"}], "effects": [{"consume": 0}],
                    "result": {"void": True}, "entry": consumer_spec})
    return out


SOURCE = {"pool_pair_make": "pool_pair", "pool_pair_dispose": "pool_pair", "pool_pair_dispose_len": "pool_pair",
          "arena_pair_make": "arena_pair", "arena_pair_dispose": "arena_pair"}


def source_of(name):
    return here / "fixtures" / (SOURCE.get(name, name) + ".c")


def drive(work, interface, name, **spec):
    path = Path(work) / (name + ".json")
    path.write_text(json.dumps(rows(interface, name, **spec)))
    run = subprocess.run([opts.driver, "--source", source_of(name), "--admit-function", name,
                          "--contracts", path, "--lean", opts.lean, "-I", here / "include", "-I", shared / "include"],
                         capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"status": "error", "reason": (run.stderr or run.stdout)[-300:]}


def compose(work, producer_graph, consumer_graph):
    a, b = Path(work) / "producer.ir", Path(work) / "consumer.ir"
    a.write_text(producer_graph)
    b.write_text(consumer_graph)
    run = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "compose-run", a, b], cwd=work, env=env,
                         capture_output=True, text=True, timeout=600)
    verdict = run.stdout.strip() or "error: " + run.stderr.strip()[:200]
    # Native composition, compared with Lean's per-exit report at every exit.
    exits = subprocess.run([opts.lean, "--run", Path(work) / "Run.lean", "compose-exits", a, b], cwd=work, env=env,
                           capture_output=True, text=True, timeout=600).stdout.splitlines()
    native = subprocess.run([opts.kernel, "--compose", a, b], capture_output=True, text=True, timeout=600).stdout.splitlines()
    problem = compare_exits(native, exits)
    native_verdict = next((json.loads(l)["verdict"] for l in native if '"verdict"' in l), None)
    if problem or native_verdict != verdict:
        DIFFERENTIAL.append(f"{problem}; native {native_verdict}, Lean compose-run {verdict}")
    return verdict


def bind(work, interface, producer, consumer, producer_spec, consumer_spec, graphs):
    try:
        return _bind(interface, producer, consumer, producer_spec, consumer_spec, graphs)
    except (ValueError, KeyError, IndexError, TypeError) as error:
        return "refused: " + str(error)[:160]


def _bind(interface, producer, consumer, producer_spec, consumer_spec, graphs):
    interfaces_ = interface if isinstance(interface, tuple) else (interface, interface)
    sides = []
    for name, spec, graph, kind, interface in ((producer, producer_spec, graphs[0], "producer", interfaces_[0]),
                                               (consumer, consumer_spec, graphs[1], "consumer", interfaces_[1])):
        source = source_of(name)
        contract = [normalize(r) for r in (rows(interface, name, producer_spec=spec) if kind == "producer"
                                           else rows(interface, name, consumer_spec=spec))]
        tx = Translation(opts.clang, [source], [str(here / "include"), str(shared / "include")], [], [],
                         scoped_admission=True)
        ast, _ = tx.parse(source, opts.audit, [name], function_contracts=json.dumps(contract).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        row, = [r for r in contract if r["function"] == name]
        record_name = spec["container"]
        from composition_correspondence import _container
        record, type_name = _container(ast, record_name)
        descriptor_type = [r for r in contract if r.get("effect") == "allocator_acquire"][0]
        acq_decl = [d for d in ast["inner"] if d.get("kind") == "FunctionDecl" and d.get("name") == descriptor_type["function"]][0]
        params = [c for c in acq_decl.get("inner", []) if c["kind"] == "ParmVarDecl"]
        descriptor_pointer = params[descriptor_type["parameter"]["descriptor"]]["type"]["qualType"]
        by_name = {f["name"]: f for f in record.get("inner", []) if f.get("kind") == "FieldDecl"}
        layout = container_layout(tx, source, record, type_name, (descriptor_pointer,), {by_name[spec["owned"]]["id"]},
                                  ast if kind == "producer" else None)
        sides.append(dict(tx=tx, source=source, ast=ast, row=row, graph=graph, layout=layout))
    try:
        return "bound: " + json.dumps(check(*sides))
    except (ValueError, KeyError, IndexError, TypeError) as error:
        return "refused: " + str(error)[:160]
    finally:
        for side in sides:
            side["tx"].close()


def variant(text, *replacements):
    for before, after in replacements:
        assert before in text, before
        text = text.replace(before, after, 1)
    return text


with tempfile.TemporaryDirectory() as work:
    (Path(work) / "Run.lean").write_text("import ResourceCFG\n")
    report, failures, graphs = {}, [], {}

    def record(name, ok, detail):
        report[name] = {"qualified": ok, **detail}
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {json.dumps(detail)[:300]}")
        if not ok:
            failures.append(name)

    # Producers and consumers verified on their own (native kernel and Lean, per provider).
    for name, interface, spec in (("pool_pair_make", "pool", dict(producer_spec=POOL_OUT)),
                                  ("arena_pair_make", "arena", dict(producer_spec=ARENA_OUT)),
                                  ("pool_pair_dispose", "pool", dict(consumer_spec=POOL_IN)),
                                  ("pool_pair_dispose_len", "pool", dict(consumer_spec=dict(POOL_IN, extent="len"))),
                                  ("arena_pair_dispose", "arena", dict(consumer_spec=ARENA_IN)),
                                  ("pool_factory", "pool", dict(producer_spec=POOL_OUT)),
                                  ("pool_fixed", "pool", dict(producer_spec=POOL_FIXED_OUT)),
                                  ("pool_dispose", "pool", dict(consumer_spec=POOL_IN)),
                                  ("pool_twin", "pool", dict(consumer_spec=POOL_IN))):
        receipt = drive(work, interface, name, **spec)
        graphs[name] = receipt.get("lowering", {}).get("ir", "")
        record(f"verify {name}", receipt["status"] == "verified_with_trust",
               {"driver": receipt["status"], "provider_verification": "native kernel and Lean, per provider"})
    inspect = drive(work, "pool", "pool_inspect", consumer_spec=POOL_IN)
    graphs["pool_inspect"] = inspect.get("lowering", {}).get("ir", "")

    # Source-bound composition: one configured translation unit per pair. Abstract graph
    # composition (Lean) and source binding are reported separately.
    pairs = [("pool_pair_make", "pool_pair_dispose", "pool", POOL_OUT, POOL_IN, "accepted", "bound"),
             ("arena_pair_make", "arena_pair_dispose", "arena", ARENA_OUT, ARENA_IN, "accepted", "bound"),
             ("pool_pair_make", "pool_pair_dispose_len", "pool", POOL_OUT, dict(POOL_IN, extent="len"), "unsupported", "refused"),
             # Cross-translation-unit pairs: the abstract composition holds, source binding is refused.
             ("pool_factory", "pool_dispose", "pool", POOL_OUT, POOL_IN, "accepted", "refused: cross-translation-unit"),
             ("pool_fixed", "pool_dispose", "pool", POOL_FIXED_OUT, POOL_IN, "accepted", "refused: cross-translation-unit"),
             # A structurally identical container declared separately in another unit.
             ("pool_factory", "pool_twin", "pool", POOL_OUT, POOL_IN, "accepted", "refused: cross-translation-unit")]
    for producer, consumer, interface, ps, cs, verdict, binding in pairs:
        composed = compose(work, graphs[producer], graphs[consumer])
        bound = bind(work, interface, producer, consumer, ps, cs, (graphs[producer], graphs[consumer]))
        record(f"{producer} -> {consumer}", composed == verdict and bound.startswith(binding),
               {"compose": composed, "binding": bound[:200], "composition_engine": ENGINE})
    # The pool producer against the arena consumer: different containers and interfaces.
    composed = compose(work, graphs["pool_pair_make"], graphs["arena_pair_dispose"])
    bound = bind(work, ("pool", "arena"), "pool_pair_make", "arena_pair_dispose", POOL_OUT, ARENA_IN,
                 (graphs["pool_pair_make"], graphs["arena_pair_dispose"]))
    record("pool producer -> arena consumer", composed != "accepted" and bound.startswith("refused"),
           {"compose": composed, "binding": bound[:200], "composition_engine": ENGINE})
    record("consumer observes a member outside the composed profile", inspect["status"] == "unsupported",
           {"driver": inspect["status"], "reason": inspect.get("reason", "")[:160]})

    # A coordinated corruption both engines and the abstract composition accept: the
    # extent premise moved to `max_size` on both sides. Source binding must refuse it.
    P, C = graphs["pool_pair_make"], graphs["pool_pair_dispose"]
    try:
        pg = variant(P, ("exit_child 7 5", "exit_child 7 6"), ("owned_extent 7 0 5", "owned_extent 7 0 6"),
                     ("store_value 1 0 5 320 5", "store_value 1 0 5 320 3"),
                     ("store_value 1 0 6 384 3", "store_value 1 0 6 384 5"))
        cg = variant(C, ("entry_child 3 3 nullable", "entry_child 3 4 nullable"),
                     ("member 0 3 ulong 64 448", "member 0 4 ulong 64 512")
                     if "member 0 3 ulong 64 448" in C else ("member 0 3 ulong 64 320", "member 0 4 ulong 64 384"))
        composed = compose(work, pg, cg)
        bound = bind(work, "pool", "pool_pair_make", "pool_pair_dispose", POOL_OUT, POOL_IN, (pg, cg))
        record("extent premise moved to max_size on both sides", composed == "accepted" and bound.startswith("refused"),
               {"compose": composed, "binding": bound[:200], "composition_engine": ENGINE})
    except AssertionError as missing:
        record("extent premise moved to max_size on both sides", False, {"graph lacks": str(missing)})
    record("native composition agrees with Lean at every exit of every pair", not DIFFERENTIAL,
           {"disagreements": DIFFERENTIAL[:10]})
    report["failures"] = failures
    (opts.results / "composition.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FAILED: " + ", ".join(failures) if failures else "All composition checks qualified.")
    raise SystemExit(1 if failures else 0)
