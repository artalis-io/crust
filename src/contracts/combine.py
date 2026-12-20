#!/usr/bin/env python3
"""Increment D: the reference validator of a function's combined conditional contract.

Composes two independently qualified entry alternatives of one function into its combined receipt
(`crust.alternatives.v1`), or refuses. The native validator (`crust combine`) implements the same checks
independently; both must emit byte-identical canonical receipts. This validator re-verifies each alternative
through the reference route (`crust-contracts`, Lean replay) and never consumes the native validator's verdict.

Usage: combine.py REQUEST --driver CRUST_CONTRACTS --lean LEAN [--check COMBINED...]
REQUEST: {"function", "source", "configuration": {"includes", "systems", "defines"},
          "alternatives": [{"contracts", "providers", "native_receipt", "reference_receipt"}, ...]}

The combined receipt states each alternative's premises and guarantees under its own condition, never
unconditionally; `premises_discharged` is false: the partition is over the branch conditions, and no branch premise
is established by the composition. No allocation identity between the alternatives is stated.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path


class Refused(Exception):
    pass


def need(ok, reason):
    if not ok:
        raise Refused(reason)


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


def skip(text, i):
    """Skip whitespace and comments from offset i."""
    while True:
        while i < len(text) and text[i] in " \t\r\n":
            i += 1
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = len(text) if j < 0 else j + 2
        elif text.startswith("//", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j + 1
        else:
            return i


def program_point(text, function, accessor):
    """The condition's program point, from the source: the function's first statement declares the condition value,
    read through `accessor` from a formal, and the next statement is an `if` testing exactly that value."""
    m = re.search(r"\b" + re.escape(function) + r"\s*\([^)]*\)\s*\{", text)
    need(m is not None, "the function's definition is not found in its unit")
    i = skip(text, m.end())
    d = re.compile(r"(?:const\s+)?[A-Za-z_]\w*\s*\*\s*([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)\s*\(\s*([A-Za-z_]\w*)\s*\)\s*;"
                   ).match(text, i)
    need(d is not None and d.group(2) == accessor,
         "the condition's program point is not the function's entry read through its accessor")
    j = skip(text, d.end())
    t = re.compile(r"if\s*\(\s*!?\s*" + re.escape(d.group(1)) + r"\s*\)").match(text, j)
    need(t is not None, "the condition's program point is not tested by the next statement")
    return {"declaration_line": text.count("\n", 0, i) + 1, "test_line": text.count("\n", 0, j) + 1,
            "formal": d.group(3)}


def load(path):
    try:
        return json.loads(Path(path).read_text())
    except (OSError, ValueError):
        raise Refused("a component receipt or contract is unreadable: %s" % Path(path).name)


def reference_route(args, request, alt):
    cfg = request["configuration"]
    out = []
    for i in cfg.get("includes", []):
        out += ["-I", i]
    for s in cfg.get("systems", []):
        out += ["--system", s]
    for d in cfg.get("defines", []):
        out += ["-D", d]
    run = subprocess.run([args.driver, "--source", request["source"], "--admit-function", request["function"],
                          "--contracts", alt["contracts"], "--lean", args.lean, *out,
                          *sum((["--provider", p] for p in alt.get("providers", [])), [])],
                         capture_output=True, text=True, timeout=7200)
    try:
        return json.loads(run.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        raise Refused("an alternative does not reproduce: the reference route produced no receipt")


def strip_status(ps):
    return [{k: v for k, v in p.items() if k != "status"} for p in ps or []]


def combine(args, request):
    function = request["function"]
    alts = request.get("alternatives") or []
    need(len(alts) == 2, "the composition needs exactly two alternatives")
    source = Path(request["source"]).read_bytes()
    unit = sha(source)
    loaded = []
    for alt in alts:
        rows = load(alt["contracts"])
        row = next((r for r in rows if isinstance(r, dict) and r.get("function") == function), None)
        need(row is not None, "an alternative's contract has no row for the function")
        condition = (row.get("entry") or {}).get("condition")
        need(isinstance(condition, dict), "an alternative's contract has no entry condition")
        n, r = load(alt["native_receipt"]), load(alt["reference_receipt"])
        # qualified component receipts
        need(n.get("status") == "native_verified" and n.get("function") == function and
             r.get("status") == "verified_with_trust" and (r.get("witness") or {}).get("verdict") == "accepted",
             "a component receipt is not a qualified verification")
        # digest binding: each receipt bound to its own contents, to the other route's receipt and to the unit
        need(sha((n.get("lowering") or {}).get("ir", "")) == n.get("graph_sha256") and
             sha(n.get("kernel_ir") or "") == n.get("kernel_graph_sha256"),
             "a component receipt is modified: its graph digests do not bind its graphs")
        need(n.get("source_sha256") == unit, "a component receipt is stale: its unit is not the current source")
        need((r.get("source_correspondence") or {}).get("graph_sha256") == n.get("graph_sha256") and
             r.get("kernel_graph_sha256") == n.get("kernel_graph_sha256") and
             r.get("requires") == n.get("trusted_premises") and r.get("ensures") == n.get("ensures"),
             "a component receipt is modified: the native and reference receipts disagree")
        loaded.append((alt, row, condition, n, r))
    (_, rowa, ca, na, _), (_, rowb, cb, nb, _) = loaded
    need(rowa.get("function") == rowb.get("function") and rowa.get("linkage") == rowb.get("linkage") and
         na.get("source_sha256") == nb.get("source_sha256") and na.get("compiler") == nb.get("compiler") and
         na.get("profile") == nb.get("profile"),
         "the alternatives are not the same configured function")
    need(all(ca.get(k) == cb.get(k) for k in ("member", "designates", "accessor")),
         "the alternatives' conditions are not the same source-bound value")
    need(isinstance(ca.get("null"), bool) and isinstance(cb.get("null"), bool) and ca["null"] != cb["null"],
         "the alternatives' conditions are not complementary")
    point = program_point(source.decode("utf-8", "replace"), function, ca["accessor"])
    # complete transitive provenance: every premise a component propagated from a direct callee is in its premises
    for _, _, _, n, _ in loaded:
        propagated = [x for d in n.get("dispatch_providers") or [] for x in d.get("premises") or []
                      if x.get("disposition") == "propagated"]
        inherited = [p for p in n.get("trusted_premises") or [] if "[inherited via the direct call of" in p]
        need(len(propagated) == len(inherited), "a component receipt's transitive provenance is incomplete")
    # reproduction through this validator's own route (the reference route)
    for alt, _, _, _, r in loaded:
        fresh = reference_route(args, request, alt)
        for key in ("status", "kernel_graph_sha256", "requires", "ensures"):
            need(fresh.get(key) == r.get(key), "an alternative does not reproduce: %s" % key)
        need((fresh.get("witness") or {}).get("verdict") == "accepted" and
             (fresh.get("source_correspondence") or {}).get("graph_sha256") ==
             (r.get("source_correspondence") or {}).get("graph_sha256") and
             strip_status(fresh.get("dispatch_providers")) == strip_status(r.get("dispatch_providers")),
             "an alternative does not reproduce: graph, binding or Lean verdict")
    formal, member = point["formal"], ca["member"]
    ordered = sorted(loaded, key=lambda x: not x[2]["null"])  # the null alternative first
    out_alts = []
    for alt, _, c, n, r in ordered:
        under = "under %s->%s %s NULL: " % (formal, member, "==" if c["null"] else "!=")
        out_alts.append({
            "condition": "null" if c["null"] else "non-null",
            "native_receipt_sha256": sha(Path(alt["native_receipt"]).read_bytes()),
            "reference_receipt_sha256": sha(Path(alt["reference_receipt"]).read_bytes()),
            "effective_contracts_sha256": n.get("effective_contracts_sha256"),
            "graph_sha256": n.get("graph_sha256"), "kernel_graph_sha256": n.get("kernel_graph_sha256"),
            "status": {"native": n.get("status"), "reference": r.get("status"),
                       "lean": (r.get("witness") or {}).get("verdict")},
            "premises": [under + p for p in n.get("trusted_premises") or []],
            "guarantees": [under + g for g in n.get("ensures") or []],
            "provenance": [under + p for p in n.get("trusted_premises") or []
                           if "[inherited via the direct call of" in p]})
    return {
        "schema": "crust.alternatives.v1",
        "function": {"name": function, "linkage": rowa.get("linkage"), "unit_sha256": unit,
                     "compiler": na.get("compiler"), "profile": na.get("profile")},
        "condition": {"member": member, "designates": ca["designates"], "accessor": ca["accessor"], "formal": formal,
                      "point": {"declaration_line": point["declaration_line"], "test_line": point["test_line"]},
                      "partition": ["null", "non-null"]},
        "alternatives": out_alts,
        "coverage": "exhaustive over the branch conditions: the entry value of %s->%s is null or non-null" % (
            formal, member),
        "premises_discharged": False,
        "verdict": "verified_under_conditional_premises",
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("request", type=Path)
    cli.add_argument("--driver", required=True)
    cli.add_argument("--lean", required=True)
    cli.add_argument("--check", nargs="*", type=Path, default=None)
    args = cli.parse_args()
    try:
        combined = canonical(combine(args, json.loads(args.request.read_text())))
    except Refused as refusal:
        sys.stdout.write(canonical({"refused": str(refusal)}))
        return 1
    if args.check is None:
        sys.stdout.write(combined)
        return 0
    results = []
    for path in args.check:
        try:
            supplied = canonical(json.loads(path.read_text()))
        except (OSError, ValueError):
            supplied = None
        results.append({"file": path.name, "matches": supplied == combined})
    sys.stdout.write(canonical({"checked": results}))
    return 0 if all(x["matches"] for x in results) else 1


if __name__ == "__main__":
    sys.exit(main())
