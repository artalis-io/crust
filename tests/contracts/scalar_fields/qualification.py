"""Opt-in scalar field profile. Run independently of the frozen registration."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = argparse.ArgumentParser(description=__doc__)
for flag in ("clang", "audit", "driver", "crust", "lean", "results", "system"):
    cli.add_argument("--" + flag, required=True, type=Path)
cli.add_argument("--keel", type=Path)
cli.add_argument("--baseline", type=Path)
o = cli.parse_args()
root = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(root / "src/admission"), str(root / "src/contracts")]
from translation import Translation
from allocator_correspondence import check
from record_members import container_layout, record_layout
from function_effects import normalize
from entry_premises import missing

shared = root / "tests/contracts/typed_instances"
o.results.mkdir(parents=True, exist_ok=True)
report = {}
failures = []


def record(label, ok, **facts):
    report[label] = dict(passed=bool(ok), **facts)
    if not ok:
        failures.append(label)
    print(label, report[label], flush=True)
    (o.results / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")


def run(argv):
    p = subprocess.run(argv, capture_output=True, text=True, timeout=3600)
    try:
        return json.loads(p.stdout if argv[0] == o.crust else p.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        raise RuntimeError((p.stderr or p.stdout)[-1500:])


def routes(label, source, inc, rows, paths=None):
    name = rows[-1]["function"]
    contracts.write_text(json.dumps(rows, indent=1))
    flags = sum((["-I", str(i)] for i in inc), []) + ["--system", str(o.system)]
    n = run([o.crust, "verify", "--function", name, "--contracts", contracts, *flags, source])
    p = run([o.driver, "--source", source, "--admit-function", name, "--contracts", contracts,
             "--lean", o.lean, *flags])
    status = [n["status"], p["status"]]
    if paths is None:
        record(label, status == ["unsupported"] * 2, status=status,
               reason=(n.get("reason") or "")[:250])
        return
    same = all(n.get(k) == p.get(k) for k in ("ensures", "source_correspondence", "lowering"))
    trust = p.get("requires", [])
    graph = p.get("lowering", {}).get("ir", "")
    count = p.get("source_correspondence", {}).get("feasible_source_paths")
    extra = [x for x in trust if "crust.entry.E13 " in x]
    guarded = rows[-1]["entry"]["predicate"].startswith("all,live,")
    ok = (status == ["native_verified", "verified_with_trust"] and same and count == paths and
          n["trusted_premises"] == trust and len(extra) == 1 and p["witness"]["verdict"] == "accepted" and
          ("entry_root_nullable" in graph) == guarded and
          ("A null receiver returns 0 without reading any record member" in p["ensures"]) == guarded and
          all("live receiver only" in t for t in trust if guarded and "crust.entry." in t))
    record(label, ok, status=status, identical=same, paths=count, premises=len(trust), conditional=extra,
           ir_sha256=hashlib.sha256(graph.encode()).hexdigest(), reason=n.get("reason"))
    for suffix, obj in (("native", n), ("reference", p), ("contract", rows)):
        (o.results / f"{label}.{suffix}.json").write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
    return graph, trust


def corruptions(source, rows, graph, trust, alternate=None):
    normal = [normalize(r) for r in rows]
    entry = dict(normal[-1]["parameter"], const_receiver=True)
    if alternate is None:
        record("missing E13", any(k == "E13" for k, _ in missing(
            [x for x in trust if "crust.entry.E13 " not in x], entry, 40)))
    includes = [str(shared / "include")]
    tx = Translation(o.clang, [source], includes, [], [str(o.system)], scoped_admission=True)
    try:
        ast, _ = tx.parse(source, o.audit, ["reader"], function_contracts=json.dumps(alternate or normal).encode(),
                          literal_array_bounds=True, layout_operands=True, resource_operands=True)
        edits = [
                ("positive trace", "", ""),
                ("return", "return_int 1", "return_int 0"),
                ("short circuit", "edges 1 2", "edges 2 1"),
                ("overlap", "int:32:12:4", "int:32:8:4"),
                ("false null arm", "receiver shared", "receiver shared\nentry_root_nullable")]
        if alternate:
            edits = [("coordinated source and graph", "edges 1 2", "edges 2 1")]
        for label, old, new in edits:
            altered = graph.replace(old, new)
            assert label == "positive trace" or altered != graph, graph
            ir = source.with_suffix(".ir")
            ir.write_text(altered)
            n = run([o.crust, "correspond", "--function", "reader", "--contracts", contracts, "--graph", ir,
                     "-I", includes[0], "--system", o.system, source]).get("trace", {})
            p = {}
            try:
                check(ast, source, source.read_bytes(), "reader", altered, normal, tx.files[str(source)],
                      sizes=lambda t: tx.type_sizes(source, [t])[t],
                      records=lambda tag, d=(): record_layout(tx, source, ast, tag, d),
                      containers=lambda r, t, d, ids, a=None: container_layout(tx, source, r, t, d, ids, a),
                      trace=p)
            except (ValueError, KeyError, IndexError, TypeError):
                if not p.get("refused"):
                    raise
            p = json.loads(json.dumps(p))
            same = all(p.get(k) == n.get(k) for k in ("needs", "refused", "result", "binding", "paths"))
            refused = p.get("refused") and n.get("refused")
            accepted = same and p.get("result")
            record(label, accepted if not old else refused and same,
                   identical=same, python=p.get("refused"), native=n.get("refused"))
    finally:
        tx.close()


def synthetic(work):
    src = work / "reader.c"
    code = """#include "pool.h"
typedef enum { Idle, Ready } Mode;
typedef struct {
    PoolAllocator *alloc;
    Mode mode;
    int flag;
    char *data;
    size_t cap;
    void (*callback)(void);
} Stream;
int reader(const Stream *s) { return s->flag == 0 || s->mode == Ready; }
"""
    src.write_text(code)
    plan = "any,eq0:flag@12,eq:mode@8:Ready=1"
    entry = dict(designation="direct", container="Stream", alignment=8, descriptor="alloc", owned="data",
                 nullable=True, extent="cap", scalars=["cap"], predicate=plan)
    row = dict(function="reader", linkage="external", evidence="definition", effects=[], entry=entry,
               permissions=[dict(parameter=0, permission="shared")], result=dict(scalar=True))
    rows = json.loads((shared / "interfaces.json").read_text())["pool"] + [row]
    inc = [shared / "include"]
    graph, trust = routes("disjunction", src, inc, rows, 6)
    if graph:
        corruptions(src, rows, graph, trust)
        # Parse a valid alternate expression. Compare the edited source and
        # corresponding reversed edge against the original trusted field plan.
        src.write_text(code.replace("flag == 0", "flag != 0"))
        alternate = [normalize(r) for r in rows]
        alternate[-1]["parameter"]["predicate"] = plan.replace("eq0:", "ne0:")
        corruptions(src, rows, graph, trust, alternate)
    src.write_text(code.replace("s->flag == 0 ||", "s && s->flag != 0 &&"))
    nullable = dict(row, entry=dict(entry, predicate="all,live,ne0:flag@12,eq:mode@8:Ready=1"))
    routes("nullable_both", src, inc, rows[:-1] + [nullable], 8)
    for label, before, after in [
            ("volatile", "int flag", "volatile int flag"),
            ("atomic", "int flag", "_Atomic int flag"),
            ("wrong width", "int flag", "long flag"),
            ("wrong sign", "int flag", "unsigned int flag"),
            ("side effect", "s->flag == 0", "(s++, 0)"),
            ("indirect call", "s->flag == 0", "(s->callback(), 0)"),
            ("wrong enum value", "Idle, Ready", "Idle, Ready = 3"),
            ("unsafe guard", "s->flag == 0", "s"),
            ("changed operand", "s->flag == 0", "s->flag != 0")]:
        src.write_text(code.replace(before, after))
        routes(label, src, inc, rows)
    src.write_text(code)
    for label, pred in [("wrong offset", plan.replace("@12", "@8")), ("missing premise", None)]:
        row["entry"] = {k: v for k, v in entry.items() if k != "predicate"}
        if pred:
            row["entry"]["predicate"] = pred
        routes(label, src, inc, rows)
    raw = normalize(dict(row, entry=entry))
    raw["parameter"]["mode"] = "exclusive"
    routes("raw exclusive", src, inc, rows[:-1] + [raw])


def production(k):
    reg = json.loads((root / "tests/ownership_adoption/generality/registration.json").read_text())
    source = k / reg["unit"]
    assert hashlib.sha256(source.read_bytes()).hexdigest() == reg["unit_sha256"]
    inc = [k / s for s in ("build/alloc_config/8", "include", "src", "src/protocols/http",
                            "src/protocols/http2", "vendor/llhttp")]
    for tag, pred in {
            "begun": "all,eq:body_mode@48:KL_HTTP_BODY_STREAM=3,nz:headers_sent@44",
            "open": "all,live,eq:body_mode@48:KL_HTTP_BODY_STREAM=3,nz:headers_sent@44,zero:stream_ended@116",
            "can_begin": "all,live,zero:headers_sent@44,zero:stream_ended@116,ne:body_mode@48:KL_HTTP_BODY_STREAM=3",
    }.items():
        path, = o.baseline.glob("*-kl_http_response_stream_" + tag + ".contract.json")
        rows = json.loads(path.read_text())
        assert "predicate" not in rows[-1]["entry"]
        rows[-1]["entry"]["predicate"] = pred
        routes(tag, source, inc, rows, 3 if tag == "begun" else 5)


with tempfile.TemporaryDirectory() as tmp:
    contracts = Path(tmp) / "rows.json"
    if o.keel:
        production(o.keel)
    synthetic(Path(tmp).resolve())
if failures:
    raise SystemExit(", ".join(failures))
