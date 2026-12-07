"""N3: obligation-level differential of the native and the Python source correspondence.

Inputs to both checkers are identical for every case: the same graph text, the
same normalized contracts, and the same source bytes. The Python checker
(`allocator_correspondence.check`, with its reporting-only trace) receives
the graph from the qualified route's lowering. The native library receives
that same graph text through `crust correspond`, a qualification instrument
with no verification status, which parses the source separately in process.

The two traces must be equal:

- every obligation evaluation, in order, with its outcome and path context;
- each path's choices, source events and graph events (AST ids replaced by
  stable names);
- the typed source-to-graph binding;
- the correspondence result object;
- the refusal reason.

Inputs:

- every configured fixture of the existing suites (`cases.py`);
- the composition pairs and the two N2 discrepancy controls;
- optionally Keel `buf_destroy` and the factory under its labelled
  hypothetical alignment;
- every coordinated graph-corruption control of the suites, which both
  checkers must also refuse;
- deterministically generated graph mutations;
- deterministically generated source mutations of the fixtures, whose graphs
  are the qualified lowering of the mutated source, so source and graph change
  together.

Agreement is qualification evidence, not a proof of either checker.
"""
import argparse
import importlib.util
import json
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from functools import cache
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("crust", "clang", "audit", "results"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--keel", type=Path)
cli.add_argument("--bitnet", type=Path)
cli.add_argument("--system", type=Path)
cli.add_argument("--graph-mutations", type=int, default=6)
cli.add_argument("--source-mutations", type=int, default=3)
cli.add_argument("--seed", type=int, default=20261207)
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / "src/contracts"), str(ROOT / "src/admission"), str(ROOT / "tests/contracts/native_correspondence")]
from translation import Translation  # noqa: E402
from function_effects import normalize  # noqa: E402
from allocator_correspondence import check as correspond  # noqa: E402
from record_members import record_layout, container_layout  # noqa: E402
import cases  # noqa: E402

spec = importlib.util.spec_from_file_location("decoder_differential", ROOT / "tests/formal/decoder_differential.py")
generic = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generic)

records = ROOT / "tests/contracts/exported_records"
typed = ROOT / "tests/contracts/typed_instances"
POOL = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
            descriptor="alloc", owned="data", extent="cap")
ARENA = dict(allocator=0, discarded=[], input=1, container="arena_buf", first_member="base", alignment=8,
             descriptor="arena", owned="bytes", extent="size")
POOL_IN = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
               nullable=True, extent="cap")
ARENA_IN = dict(container="arena_buf", first_member="base", alignment=8, descriptor="arena", owned="bytes",
                nullable=True, extent="size")
interfaces = json.loads((typed / "interfaces.json").read_text())


def base(interface):
    rows = json.loads(json.dumps(interfaces[interface]))
    acquire, = [r for r in rows if r["effect"] == "allocator_acquire"]
    acquire["parameter"]["alignment"] = 16 if interface == "pool" else 8
    return rows


def factory(name, interface, spec):
    return base(interface) + [
        {"function": "pool_valid" if interface == "pool" else "arena_valid", "linkage": "internal",
         "effect": "descriptor_query", "evidence": "definition", "parameter": {"descriptor": 0}},
        {"function": name, "linkage": "external", "effect": "exported_record", "evidence": "definition", "parameter": spec}]


def provider(name, interface, entry):
    return base(interface) + [{"function": name, "linkage": "external", "evidence": "definition",
                               "permissions": [{"parameter": 0, "permission": "owned"}], "effects": [{"consume": 0}],
                               "result": {"void": True}, "entry": entry}]


INC = [records / "include", typed / "include"]
EXTRA = [cases.Case("composition pool_pair_make", "composition", records / "fixtures/pool_pair.c", "pool_pair_make",
                    factory("pool_pair_make", "pool", POOL), INC),
         cases.Case("composition pool_pair_dispose", "composition", records / "fixtures/pool_pair.c", "pool_pair_dispose",
                    provider("pool_pair_dispose", "pool", POOL_IN), INC),
         cases.Case("composition arena_pair_make", "composition", records / "fixtures/arena_pair.c", "arena_pair_make",
                    factory("arena_pair_make", "arena", ARENA), INC),
         cases.Case("composition arena_pair_dispose", "composition", records / "fixtures/arena_pair.c",
                    "arena_pair_dispose", provider("arena_pair_dispose", "arena", ARENA_IN), INC),
         cases.Case("composition pool_pair_dispose_len", "composition", records / "fixtures/pool_pair.c",
                    "pool_pair_dispose_len", provider("pool_pair_dispose_len", "pool", dict(POOL_IN, extent="len")), INC)]
if opts.keel:
    keel_inc = [opts.keel / "include", opts.keel / "src"]
    adoption = ROOT / "tests/ownership_adoption/keel"
    keel_source = opts.keel / "src/protocols/http/http_body_reader_buffer.c"
    destroy = json.loads((adoption / "buf_destroy.json").read_text())
    factory_rows = json.loads((adoption / "buffer_factory.json").read_text())
    acquire, = [r for r in factory_rows if r["effect"] == "allocator_acquire"]
    acquire["parameter"]["alignment"] = 8  # the labelled hypothetical premise, as the assessment applies it
    EXTRA += [cases.Case("keel buf_destroy", "keel", keel_source, "buf_destroy", destroy, keel_inc),
              cases.Case("keel factory (hypothetical alignment)", "keel", keel_source, "kl_http_body_reader_buffer",
                         factory_rows, keel_inc)]
SYSTEMS = [opts.system] if opts.system else []

# Adversarial sources (fixtures/adversarial.c): constructs outside the admitted
# subset, the exploration limit, and descriptor and pointer forms. Lowering would
# refuse most of them first, so each is checked against the graph of `donor`, an
# admitted function of the same unit: the source analysis refuses before the
# graph is read. Each case names the refusal both checkers must give (None:
# a later obligation decides, against the donor's graph). "self": lowering
# admits the function, so it is checked against its own graph, with mutations.
ADVERSARIAL = {"exhaust": (1, "too many acquisition outcomes"), "at_limit": (1, None),
               "loop": (1, "unaccounted executable source operation WhileStmt"),
               "branch_switch": (1, "unaccounted executable source operation SwitchStmt"),
               "jump": (1, "unaccounted executable source operation GotoStmt"),
               "other_call": (1, "unaccounted call"), "value_comparison": (1, "unsupported comparison"),
               "scalar_assignment": (1, "unsupported assignment destination"),
               "pointer_operand": (1, "unsupported pointer member operand"),
               "released_difference": (1, "unsupported released pointer"),
               "released_typed_displacement": (1, "unsupported released pointer displacement"),
               "global_descriptor": (1, "descriptor operand is not a local descriptor"),
               "descriptor_copy": (1, "self"), "descriptor_write": (2, "self"),
               "descriptor_exposes": (2, "descriptor write exposes a tracked pointer"),
               "descriptor_place": (1, None)}
DONOR, EXPECTED = {}, {}
adversarial_source = Path(__file__).resolve().parent / "fixtures/adversarial.c"
for function, (arity, expected) in ADVERSARIAL.items():
    label = f"adversarial {function}"
    rows = base("pool") + [{"function": "donor", "linkage": "external", "effect": "scalar_function", "evidence": "definition",
                            "parameter": [{"allocator": 0}]},
                           {"function": function, "linkage": "external", "effect": "scalar_function",
                            "evidence": "definition", "parameter": [{"allocator": i} for i in range(arity)]}]
    if expected == "self":
        rows = [r for r in rows if r["function"] != "donor"]
    EXTRA.append(cases.Case(label, "adversarial", adversarial_source, function, rows, [typed / "include"]))
    if expected != "self":
        DONOR[label], EXPECTED[label] = "donor", expected


class Python:
    """The qualified route's parse, lowering and correspondence, with the trace."""

    def __init__(self, case):
        self.case = case
        self.normalized = [normalize(r) for r in case.rows]
        systems = SYSTEMS if case.suite == "keel" else []
        lowered = DONOR.get(case.label, case.function)
        self.tx = Translation(opts.clang, [case.source], [str(i) for i in case.includes], [], [str(s) for s in systems],
                              scoped_admission=True)
        # Lowering binds the rows of the function it lowers (another function's
        # definition row is a binding error, CR851); the checkers get every row.
        lowering_rows = [r for r in self.normalized if lowered == case.function or r["function"] != case.function]
        self.ast, _ = self.tx.parse(case.source, opts.audit, [lowered],
                                    function_contracts=json.dumps(lowering_rows).encode(),
                                    literal_array_bounds=True, layout_operands=True, resource_operands=True)
        self.ir = self.tx.lowered.get(lowered, {}).get("ir")

    def trace(self, graph):
        trace = {}
        tx, source, ast = self.tx, self.case.source, self.ast
        tx.files[str(source)]  # the snapshot digest the checker is given: a harness error, never a refusal
        try:
            correspond(ast, source, source.read_bytes(), self.case.function, graph, self.normalized,
                       tx.files[str(source)], sizes=lambda t: tx.type_sizes(source, [t])[t],
                       records=cache(lambda tag, descriptors=(): record_layout(tx, source, ast, tag, descriptors)),
                       containers=lambda record, name, descriptors, owned, ast_=None:
                           container_layout(tx, source, record, name, descriptors, owned, ast_), trace=trace)
        except Exception:
            pass
        return json.loads(json.dumps(trace))

    def close(self):
        self.tx.close()


def native(case, graph, work):
    rows = Path(work) / "rows.json"
    rows.write_text(json.dumps(case.rows))
    g = Path(work) / "graph.ir"
    g.write_text(graph)
    args = [str(opts.crust), "correspond", "--function", case.function, "--contracts", str(rows), "--graph", str(g)]
    for i in case.includes:
        args += ["-I", str(i)]
    if case.suite == "keel":
        for s in SYSTEMS:
            args += ["--system", str(s)]
    run = subprocess.run([*args, str(case.source)], capture_output=True, text=True, timeout=600)
    try:
        return json.loads(run.stdout)["trace"]
    except (ValueError, KeyError):
        return {"error": (run.stdout + run.stderr)[-400:]}


ALPHABET = "graph text outside the configured alphabet"
classified = Counter()
classified_graphs = []


def differ(py, na, graph=None, label=None):
    if "needs" not in py or "needs" not in na:
        return f"harness: incomplete trace (Python keys {sorted(py)}, native {str(na)[:200]})"
    # The one classified difference, an accepted conservative restriction: the
    # native reader refuses graph text outside ASCII, which Python's str and int()
    # interpret through Unicode. The graph must contain such text, and the refusal
    # must be the native trace's only departure: its obligations an exact prefix of
    # the Python trace's, then that refusal, before any path, binding or result.
    # Python's outcome (a refusal, or acceptance) is recorded.
    if na.get("refused") == ALPHABET and py.get("refused") != ALPHABET:
        n = na["needs"]
        if (graph is not None and any(ord(c) > 127 for c in graph) and py["needs"][:len(n)] == n and
                na.get("paths") == [] and na.get("binding") == [] and na.get("result") is None):
            outcome = f"Python refuses: {py['refused']}" if py.get("refused") else "Python accepts"
            classified["native alphabet refusal; " + outcome[:80]] += 1
            classified_graphs.append({"case": label, "graph": graph, "python_refused": py.get("refused")})
            return None
        return f"alphabet refusal is not the classified restriction: Python {py.get('refused')}"
    for key in ("refused", "result", "binding", "paths", "needs"):
        if py.get(key) != na.get(key):
            a, b = py.get(key), na.get(key)
            if isinstance(a, list) and isinstance(b, list):
                k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                return f"{key} differ at {k}: Python {json.dumps(a[k:k+1])[:300]} native {json.dumps(b[k:k+1])[:300]}"
            return f"{key} differ: Python {json.dumps(a)[:300]} native {json.dumps(b)[:300]}"
    return None


def source_mutations(text, function, rng, count):
    """Seeded edits of the function body: delete, duplicate or swap statements, change literals, swap members."""
    lines = text.split("\n")
    start = next((i for i, l in enumerate(lines) if re.search(r"\b" + re.escape(function) + r"\s*\(", l) and
                  not l.rstrip().endswith(";")), None)
    if start is None:
        return []
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith("}")), None)
    if end is None:
        return []
    body = [i for i in range(start + 1, end) if lines[i].strip().endswith(";")]
    out = []
    for _ in range(count):
        if not body:
            break
        edited = list(lines)
        kind = rng.randrange(5)
        i = rng.choice(body)
        if kind == 0:
            del edited[i]
            tag = "statement deleted"
        elif kind == 1:
            edited.insert(i, edited[i])
            tag = "statement duplicated"
        elif kind == 2 and i + 1 < end and edited[i + 1].strip().endswith(";"):
            edited[i], edited[i + 1] = edited[i + 1], edited[i]
            tag = "statements swapped"
        elif kind == 3 and re.search(r"\b\d+\b", edited[i]):
            edited[i] = re.sub(r"\b(\d+)\b", lambda m: str(int(m.group(1)) + rng.choice([1, 8, -1])).lstrip("-"),
                               edited[i], count=1)
            tag = "literal changed"
        else:
            members = sorted(set(re.findall(r"->(\w+)", "\n".join(lines[start:end]))))
            found = re.findall(r"->(\w+)", edited[i])
            if len(members) < 2 or not found:
                continue
            old = found[0]
            edited[i] = edited[i].replace("->" + old, "->" + rng.choice([m for m in members if m != old]), 1)
            tag = "member substituted"
        out.append(("\n".join(edited), tag))
    return out


# The admitted graph encoding: ASCII. Python's ASCII line breaks (\n, \r\n, \r,
# \v, \f, \x1c-\x1e) and whitespace (those, \t, \x1f and space) are read exactly
# as Python reads them; any byte beyond ASCII is refused by the native reader.
EDITS = {
    "crlf line endings": lambda g: g.replace("\n", "\r\n"),
    "carriage-return line endings": lambda g: g.replace("\n", "\r"),
    "vertical-tab and form-feed separators": lambda g: g.replace(" ", "\v", 3).replace(" ", "\f", 3),
    "tab and unit-separator whitespace": lambda g: g.replace(" ", "\t", 5).replace(" ", "\x1f", 2),
    "no-break space separator": lambda g: g.replace(" ", "\u00a0", 1),
    "line separator U+2028": lambda g: g.replace("\n", "\u2028", 1),
    "Arabic-Indic digit": lambda g: re.sub(r"(?<=\s)1(?=\s)", "\u0661", g, count=1),
    "fullwidth digit": lambda g: re.sub(r"(?<=\s)1(?=\s)", "\uff11", g, count=1),
    "non-ASCII identifier": lambda g: g.replace("slot 0", "slot \u00e90", 1),
}


def encode(graph, edit):
    return EDITS[edit](graph)


ENCODING = {}
for host in ("exported_records pool_factory", "consumed_records pool_destroy", "typed_instances pool_mixed"):
    ENCODING[host] = [{"label": e, "edit": e, "native": "equal" if i < 4 else "alphabet"} for i, e in enumerate(EDITS)]
# The five classified graphs of the qualifying N3 run, frozen with Python's recorded outcome.
frozen = Path(__file__).resolve().parent / "encoding/classified.json"
if frozen.exists():
    for control in json.loads(frozen.read_text()):
        ENCODING.setdefault(control["host"], []).append(
            {"label": "frozen: " + control["label"], "graph": control["graph"], "native": "alphabet",
             "python_refused": control["python_refused"]})
cli_dump = opts.results / "classified_graphs.json"
rng = random.Random(opts.seed)
words = generic.keywords((ROOT / "formal/lean/ResourceCFG.lean").read_text())
results, failures, exercised = [], [], Counter()
mutation_table = {}
for suite, fixture, description, replacements in cases.mutations():
    mutation_table.setdefault((suite, fixture), []).append((description, replacements))


def record(label, origin, problem, py):
    for message, ok, _ in py.get("needs", []):
        exercised[message] += 1
    if py.get("refused"):
        exercised[py["refused"]] += 1
    results.append({"case": label, "origin": origin, "problem": problem, "refused": py.get("refused")})
    if problem:
        failures.append({"case": label, "origin": origin, "problem": problem})
        print(f"FAIL {label} [{origin}]: {problem[:400]}")


with tempfile.TemporaryDirectory() as work:
    all_cases = list(cases.cases()) + EXTRA
    if opts.keel:
        all_cases += list(cases.allocator_instances(opts.keel, "keel_suite.json"))
    if opts.bitnet:
        all_cases += list(cases.allocator_instances(opts.bitnet, "bitnet_suite.json"))
    for case in all_cases:
        try:
            py = Python(case)
        except Exception as error:  # the qualified route's lowering refuses: no correspondence runs
            results.append({"case": case.label, "origin": "lowering refused", "problem": None, "refused": str(error)[:120]})
            continue
        try:
            if py.ir is None:
                results.append({"case": case.label, "origin": "not lowered", "problem": None, "refused": None})
                continue
            p, n = py.trace(py.ir), native(case, py.ir, work)
            problem = differ(p, n)
            if not problem and case.label in EXPECTED and EXPECTED[case.label] and p.get("refused") != EXPECTED[case.label]:
                problem = f"adversarial case refused with {p.get('refused')!r}, not {EXPECTED[case.label]!r}"
            record(case.label, "adversarial" if case.label in DONOR else "fixture", problem, p)
            if case.label in DONOR:
                continue
            # Coordinated corruption controls: both checkers must refuse, identically.
            for description, replacements in (mutation_table.get((case.suite, case.function), [])
                                              if case.label == f"{case.suite} {case.function}" else []):
                graph = py.ir
                for old, new in replacements:
                    graph = graph.replace(old, new)
                if graph == py.ir:
                    record(f"{case.label} / {description}", "corruption", "corruption did not apply", {})
                    continue
                p, n = py.trace(graph), native(case, graph, work)
                problem = differ(p, n, graph) or (None if p.get("refused") else "corruption accepted by correspondence")
                record(f"{case.label} / {description}", "corruption", problem, p)
            # Generated graph mutations.
            for k in range(opts.graph_mutations):
                graph, tag = generic.mutate(py.ir, rng, words)
                p, n = py.trace(graph), native(case, graph, work)
                record(f"{case.label} / graph {tag} {k}", "graph mutation",
                       differ(p, n, graph, f"{case.label} / graph {tag} {k}"), p)
            # The admitted graph encoding (ASCII, with Python's ASCII line-break and
            # whitespace rules), and its fixed controls.
            for control in ENCODING.get(case.label, []):
                graph = control["graph"] if "graph" in control else encode(py.ir, control["edit"])
                p, n = py.trace(graph), native(case, graph, work)
                problem = differ(p, n, graph, control["label"])
                if not problem:
                    if control["native"] == "alphabet" and n.get("refused") != ALPHABET:
                        problem = f"encoding control not refused by the native reader: {n.get('refused')!r}"
                    elif control["native"] == "equal" and n.get("refused") == ALPHABET:
                        problem = "ASCII encoding variant refused by the native reader"
                    elif "python_refused" in control and p.get("refused") != control["python_refused"]:
                        problem = f"Python outcome {p.get('refused')!r}, recorded {control['python_refused']!r}"
                record(f"{case.label} / encoding {control['label']}", "encoding", problem, p)
        finally:
            py.close()
        # Generated source mutations: graph lowered from the mutated source.
        for text, tag in [] if case.label in DONOR else source_mutations(case.source.read_text(), case.function, rng, opts.source_mutations):
            folder = Path(tempfile.mkdtemp(dir=work)).resolve()
            mutated = folder / case.source.name
            mutated.write_text(text)
            variant = case._replace(source=mutated)
            try:
                py = Python(variant)
            except Exception:
                continue
            try:
                if py.ir is None:
                    continue
                p, n = py.trace(py.ir), native(variant, py.ir, work)
                record(f"{case.label} / source {tag}", "source mutation", differ(p, n), p)
            finally:
                py.close()

# Coverage of the Python checker's obligations.
import ast  # noqa: E402


def _messages(tree):
    """The constant message of every `need(test, message)` and `raise E(message)` in the checker."""
    out = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "need" and len(node.args) == 2:
            if isinstance(node.args[1], ast.Constant) and isinstance(node.args[1].value, str):
                out.add(node.args[1].value)
        if isinstance(node, ast.Raise) and isinstance(node.exc, ast.Call) and node.exc.args:
            arg = node.exc.args[0]
            if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                out.add(arg.value)
    return out


source_tree = ast.parse((ROOT / "src/contracts/allocator_correspondence.py").read_text())
obligations = sorted({m for m in _messages(source_tree) if m} |
                     {"unaccounted executable source operation ", "unaccounted allocator invocation operation "})
# Prefix refusals (an operation name follows) count when any instance was exercised.
for key in list(exercised):
    for prefix in ("unaccounted executable source operation ", "unaccounted allocator invocation operation "):
        if key.startswith(prefix):
            exercised[prefix] += exercised[key]
covered = [o for o in obligations if exercised.get(o)]
report = {"comparisons": len([r for r in results if r["origin"] not in ("lowering refused", "not lowered")]),
          "by_origin": dict(Counter(r["origin"] for r in results)), "failures": failures,
          "obligation_messages": len(obligations), "exercised": len(covered), "classified": dict(classified),
          "never_exercised": [o for o in obligations if not exercised.get(o)],
          "refusals_compared": dict(Counter(r["refused"] for r in results if r["refused"] and r["origin"] != "lowering refused"))}
opts.results.mkdir(parents=True, exist_ok=True)
cli_dump.write_text(json.dumps(classified_graphs, indent=1))
(opts.results / "native_correspondence.json").write_text(json.dumps({**report, "cases": results}, indent=1))
print(json.dumps({k: v for k, v in report.items() if k not in ("refusals_compared",)}, indent=1)[:3000])
if failures:
    raise SystemExit(f"{len(failures)} native/Python correspondence disagreements")
print("native and Python correspondence agree at every obligation of every comparison")
