"""Audit unchanged proof scopes and measure the parallel source-admission experiment."""
import argparse
import json
from pathlib import Path
from run import HERE


def load(path):
    return json.loads(path.read_bytes())


def identity(row):
    return {key:row.get(key) for key in ("function","result","proof_status","arithmetic","cfg_sha256",
                                         "reason","assumed_contracts","proposed_contracts","source_designations",
                                         "upstream_edits")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("work","configured","output"):
        parser.add_argument("--"+key, type=Path, required=True)
    args = parser.parse_args()
    measured = load(args.configured)
    stages = ["native_compilation","header_preprocessing","declaration_abi","contract_admission",
              "typed_cfg","source_correspondence","ownership_analysis","arithmetic_analysis",
              "independent_witness","final_whole_function"]
    original = load(args.work/"fixed17-native.json")
    original_stages = {r["function"]:r["definition_completed_stages"] for r in original["observations"]}
    groups = {}
    for group, stem in [("corpus","fixed17"),("holdout_next","fixed6"),("f1_holdout","blind")]:
        if group=="f1_holdout":
            before = load(HERE/"baseline.json")["rows"]
            after_file = load(args.work/"blind-candidate.json")
            after = after_file["rows"]
            engine = after_file["engine_sha256"]
        else:
            before = load(args.work/(stem+"-baseline.json"))["trials"]
            after_file = load(args.work/(stem+"-candidate.json"))
            after = after_file["trials"]
            engine = after_file["frozen"]["sha256"]
        if engine!=measured["engine"]["sha256"]:
            raise ValueError("candidate mismatch")
        configured = [r for r in measured["rows"] if r["cohort"]==group]
        rows = []
        for b,a,c in zip(before, after, configured, strict=True):
            if a["function"]!=c["function"] or identity(b)!=identity(a):
                raise ValueError("scope or result changed; review stages for "+a["function"])
            completed = original_stages.get(a["function"],stages[:1])
            rows.append(dict(function=a["function"],result=a["result"],whole_function_stages=completed,
                             proof_status=a["proof_status"],reason=a["reason"],verification_ms=a["verification_ms"],
                             proposed_contracts=a["proposed_contracts"],assumed_contracts=a["assumed_contracts"],
                             source_designations=a["source_designations"],upstream_edits=a["upstream_edits"],
                             configured_source_admission=c["status"],configured_diagnostic=c["reason"]))
        totals={s:sum(s in r["whole_function_stages"] for r in rows) for s in stages}
        groups[group]=dict(count=len(rows),whole_function_funnel=totals,configured_source_audited=sum(
            r["configured_source_admission"]=="source_audited" for r in rows),rows=rows)
    args.output.write_text(json.dumps(dict(engine=measured["engine"]["sha256"],groups=groups),indent=2)+"\n")


if __name__=="__main__":
    main()
