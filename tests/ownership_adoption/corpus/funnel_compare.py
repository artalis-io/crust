"""Compare two immutable adoption receipts without promoting weaker or more trusted judgments."""
import argparse
import json
from pathlib import Path
from statistics import median

from run import COHORT, digest


def compare(baseline, candidate):
    cohort = json.loads(COHORT.read_bytes())
    for receipt in (baseline, candidate):
        if receipt["cohort_sha256"] != digest(COHORT):
            raise ValueError("different preselected cohort")
        if [r["function"] for r in receipt["trials"]] != [r["function"] for r in cohort["cases"]]:
            raise ValueError("distinct functions and order must match before comparison")
    if baseline["target"] != candidate["target"] or baseline["compiler"] != candidate["compiler"]:
        raise ValueError("compiler/profile changed")
    if baseline["tool_sha256"]["clang"] != candidate["tool_sha256"]["clang"]:
        raise ValueError("different native compiler")
    rows = []
    for old, new in zip(baseline["trials"], candidate["trials"], strict=True):
        fields = ("source", "sha256", "project", "function", "mode", "pattern")
        if any(old[k] != new[k] for k in fields):
            raise ValueError(f"{new['function']}: source or mode changed")
        bound = ("proof_status", "proof_role", "arithmetic", "assumed_contracts",
                 "proposed_contracts", "source_designations", "upstream_edits", "reason",
                 "cfg_sha256", "ast_admission")
        differences = {k: {"old":old.get(k), "new":new.get(k)} for k in bound if old.get(k) != new.get(k)}
        rows.append({"function":new["function"], "old_status":old["result"], "new_status":new["result"],
                     "changed_scope_or_evidence":differences, "old_ms":old["verification_ms"],
                     "new_ms":new["verification_ms"]})
    def timing(receipt):
        unique = {}
        for r in receipt["trials"]:
            # Three json-c roles share one checker invocation.
            key = r["contract_sha256"] if r["mode"] == "linked" else r["function"]
            if key in unique and unique[key] != r["verification_ms"]:
                raise ValueError("shared invocation reported inconsistent timings")
            unique[key] = r["verification_ms"]
        return {"timed_invocations":len(unique),"sum_ms":sum(unique.values()),"median_ms":median(unique.values())}
    return {"cohort":baseline["cohort_sha256"], "baseline_engine":baseline["frozen"]["sha256"],
            "candidate_engine":candidate["frozen"]["sha256"], "baseline_summary":baseline["summary"],
            "candidate_summary":candidate["summary"], "old_time":timing(baseline), "new_time":timing(candidate),
            "rows":rows}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("--output",required=True,type=Path)
    args = p.parse_args()
    args.output.write_text(json.dumps(compare(json.loads(args.baseline.read_bytes()),
                                             json.loads(args.candidate.read_bytes())), indent=2)+"\n")
