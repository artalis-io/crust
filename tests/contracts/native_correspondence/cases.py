"""The configured fixtures and graph-corruption controls of the existing suites.

Each suite's own table (`VERIFIED`, `REJECTED`, `UNSUPPORTED`, `SUBSTITUTED`,
`ALIGNMENT`, `MUTATIONS`) and contract builder (`contracts`) are read from its
qualification script by evaluating only those definitions. The scripts are
never run, so these cases cannot drift from the suites they come from.

`cases()` yields `Case(label, suite, source, function, rows, includes)`.
`mutations()` yields `(suite, fixture, description, replacements)`, the suites'
coordinated graph corruptions: edits that both engines accept but that the
source or contract contradicts.
"""
import ast
import json
import tempfile
from collections import namedtuple
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CONTRACTS = ROOT / "tests/contracts"
TYPED = CONTRACTS / "typed_instances"
Case = namedtuple("Case", "label suite source function rows includes")
TABLES = ("POOL", "FIXED", "ARENA", "QUERY", "VERIFIED", "REJECTED", "UNSUPPORTED", "SUBSTITUTED", "ALIGNMENT",
          "MUTATIONS")


def _suite(name):
    """The suite's tables and its `contracts` builder, evaluated without running the script."""
    here = CONTRACTS / name
    tree = ast.parse((here / "qualification.py").read_text())
    keep = [n for n in tree.body if
            (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in TABLES for t in n.targets)) or
            (isinstance(n, ast.FunctionDef) and n.name in ("contracts", "default_alignment"))]
    shared = TYPED
    namespace = {"json": json, "Path": Path, "here": here, "shared": shared, "root": ROOT,
                 "interfaces": json.loads(((here if name == "typed_instances" else shared) / "interfaces.json").read_text())}
    exec(compile(ast.Module(body=keep, type_ignores=[]), str(here / "qualification.py"), "exec"), namespace)
    return here, namespace


def _rows(namespace, *args, **kwargs):
    with tempfile.TemporaryDirectory() as work:
        _, rows = namespace["contracts"](work, *args, **kwargs)
    return rows


def cases():
    # Allocator-instance providers with typed records, descriptor and owned members.
    for suite in ("typed_instances", "descriptor_fields", "owned_fields"):
        here, ns = _suite(suite)
        includes = [here / "include"] + ([] if suite == "typed_instances" else [TYPED / "include"])
        for table in ("VERIFIED", "REJECTED", "UNSUPPORTED"):
            for name, value in ns.get(table, {}).items():
                interface, formals = value[0], value[1]
                yield Case(f"{suite} {name}", suite, here / "fixtures" / f"{name}.c", name,
                           _rows(ns, name, interface, formals), includes)
    # Consumed-record providers.
    here, ns = _suite("consumed_records")
    includes = [here / "include", TYPED / "include"]
    for table in ("VERIFIED", "REJECTED", "UNSUPPORTED"):
        for name, value in ns[table].items():
            # A fixture listed again under another contract is a distinct case.
            label = name if table == "VERIFIED" or name not in ns["VERIFIED"] else f"{name} ({table.lower()} contract)"
            yield Case(f"consumed_records {label}", "consumed_records", here / "fixtures" / f"{name}.c", name,
                       _rows(ns, name, value[0], value[1]), includes)
    for label, value in ns.get("SUBSTITUTED", {}).items():
        fixture, interface, spec = value[0], value[1], value[2]
        yield Case(f"consumed_records {label}", "consumed_records", here / "fixtures" / f"{fixture}.c", fixture,
                   _rows(ns, fixture, interface, spec), includes)
    # Exported-record constructions.
    here, ns = _suite("exported_records")
    includes = [here / "include", TYPED / "include"]
    align = {"pool": 16, "arena": 8}
    for table in ("VERIFIED", "REJECTED", "UNSUPPORTED"):
        for name, value in ns[table].items():
            yield Case(f"exported_records {name}", "exported_records", here / "fixtures" / f"{name}.c", name,
                       _rows(ns, name, value[0], value[1], align[value[0]]), includes)
    for label, (fixture, interface, spec, alignment, _, _) in ns["SUBSTITUTED"].items():
        yield Case(f"exported_records {label}", "exported_records", here / "fixtures" / f"{fixture}.c", fixture,
                   _rows(ns, fixture, interface, spec, alignment), includes)
    # sizeof extents.
    here = CONTRACTS / "sizeof_extents"
    suite = json.loads((here / "suite.json").read_text())
    interface = json.loads((here / suite["interface"]).read_text())
    for fixture in suite["fixtures"]:
        rows = interface + [{"function": fixture["function"], "linkage": "external", "effect": "scalar_function",
                             "evidence": "definition", "parameter": [{"allocator": 0}]}]
        source = here / "fixtures" / f"{fixture['function']}.c"
        if source.exists():
            yield Case(f"sizeof_extents {fixture['function']}", "sizeof_extents", source, fixture["function"], rows,
                       [here / suite["include"]])


def mutations():
    for suite in ("typed_instances", "descriptor_fields", "owned_fields", "consumed_records", "exported_records"):
        _, ns = _suite(suite)
        for fixture, description, replacements in ns.get("MUTATIONS", []):
            yield suite, fixture, description, replacements


def allocator_instances(interface, suite_name):
    """The declaration-bound allocator-instance suite over an actual interface (Keel or BitNet)."""
    here = CONTRACTS / "allocator_instances"
    suite = json.loads((here / suite_name).read_text())
    contract = json.loads((here / suite["contracts"]).read_text())
    for fixture in suite["fixtures"]:
        rows = contract + [{"function": fixture["function"], "linkage": "external", "effect": "scalar_function",
                            "evidence": "definition", "parameter": [{"allocator": i} for i in range(fixture["arity"])]}]
        yield Case(f"allocator_instances {suite['interface']} {fixture['function']}", "allocator_instances",
                   (here / fixture["source"]).resolve(), fixture["function"], rows,
                   [Path(interface) / p for p in suite["include"]])
