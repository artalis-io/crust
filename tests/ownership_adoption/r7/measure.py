"""Measure the sealed selection against a separately frozen verifier and build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv, cwd):
    start = time.monotonic()
    p = subprocess.run(argv, cwd=cwd, text=True, capture_output=True, timeout=300)
    return p, round(time.monotonic()-start, 3)


def configured_args(flags, project):
    args = []
    flags = iter(flags)
    for f in flags:
        if f == "-std=c11":
            continue
        if f == "-target":
            args += ["--target", next(flags)]
        elif f == "-I":
            args += ["-I", project/next(flags)]
        elif f.startswith("-I"):
            args += ["-I", project/f[2:]]
        elif f.startswith("-D"):
            args += ["-D", f[2:]]
        else:
            args.append("--cflag="+f)
    return args


def configured_flags(frozen, case):
    if "flags" in case:
        return case["flags"]
    survey = frozen/"docs/core-c11/data"/(case["project"]+"-commands.json.gz")
    data = json.loads(gzip.decompress(survey.read_bytes()))
    tu = next(row for row in data["tus"] if row["source"] == case.get("tu",case["source"])
              and row["profile"] == "native-survey")
    return data["flags"][tu["config"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", required=True, type=Path)
    parser.add_argument("--projects", required=True, type=Path)
    parser.add_argument("--selection", required=True, type=Path)
    parser.add_argument("--seal", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--clang", required=True, type=Path)
    args = parser.parse_args()
    candidate = args.candidate.resolve()
    frozen = candidate/"crust"
    driver = candidate/"build/src/contracts/crust-contracts"
    lean = candidate/"modules/cached-lean"
    kernel = candidate/"build/src/kernel/crust-ir"
    audit = candidate/"build/src/admission/libcrust-admission-audit.so"
    if digest(args.selection) != args.seal:
        raise ValueError("selection digest differs from its pre-attempt seal")
    selection = json.loads(args.selection.read_text())
    sdk = Path(subprocess.check_output(["xcrun","--show-sdk-path"],text=True).strip())
    def stamp():
        return {str(p):digest(p) for p in (candidate/"manifest",kernel,driver,audit,lean,candidate/"modules/ResourceCFG.olean")}
    before = stamp()
    def trial(c):
        project = (args.projects / "crust" / c["project_root"]).resolve() if "project_root" in c else (args.projects/c["project"]).resolve()
        source = (project/c["source"]).resolve()
        revision = subprocess.check_output(["git","-C",project,"rev-parse","HEAD"],text=True).strip()
        if revision != c["revision"] or (c.get("source_sha256") and digest(source) != c["source_sha256"]):
            raise ValueError("selection no longer matches "+str(source))
        flags = configured_flags(frozen,c)
        with tempfile.TemporaryDirectory() as work:
            native,nt = run([args.clang,"--no-default-config",*flags,"-isysroot",sdk,"-c",source,
                             "-o",Path(work)/"definition.o"],project)
        cmd = [driver,"--admit-function",c["function"],"--source",source,"--system",sdk/"usr/include",
               *configured_args(flags,project)]
        admission,at = run(cmd,project)
        audit_result = json.loads(admission.stdout)
        passed = audit_result.get("status") == "source_audited"
        row = dict(function=c["function"],project=c["project"],source=c["source"],source_sha256=digest(source),
                   revision=revision,flags=flags,native_compilation=native.returncode==0,
                   native_diagnostic=native.stderr[:1500] if native.returncode else "",
                   frontend_admission=passed, frontend_status=audit_result.get("status"),
                   frontend_refusal=audit_result.get("reason"), contract_expressibility=c.get("contract_blocker") or
                   ("declared" if c.get("contract") else "unestablished"), contract_binding="not_run",
                   cfg_construction="not_run",source_correspondence="not_run",native_ownership="not_run",
                   independent_lean="not_run",caller_composition="not_evaluated",source_modifications=0,
                   source_annotations=0,proposed_contract_rows=(1 if c.get("contract") else 0)+len(c.get("callee_contracts",[])),trusted_premises=[],times_seconds={"native":nt,"admission":at},
                   final_judgment="unsupported",source_level_receipt=False,contract=c.get("contract"))
        reason = row["frontend_refusal"]
        if passed and c.get("contract"):
            with tempfile.TemporaryDirectory() as work:
                overlay = Path(work)/"contract.json"
                overlay.write_text(json.dumps([c["contract"],*c.get("callee_contracts",[])]))
                attempt,vt = run([*cmd,"--contracts",overlay,"--lean",lean],project)
                r = json.loads(attempt.stdout)
            row["times_seconds"]["contract_verification"] = vt
            row.update(final_judgment=r.get("status"), contract_binding=r.get("contract_binding","not_established"),
                       cfg_construction="constructed" if r.get("lowering") else "not_established",
                       source_correspondence=r.get("source_correspondence","not_established"),
                       native_ownership=r.get("ownership","not_established"),independent_lean=r.get("witness","not_established"),
                       caller_composition=r.get("caller_discharge","not_evaluated"),
                       trusted_premises=r.get("requires",[]),contract_receipt=r)
            if r.get("status") == "verified_provider":
                row["provider_ownership"] = r.get("ownership")
                row["native_ownership"] = "not_separately_reported"
            if r.get("status") in ("verified","verified_with_trust") and r.get("lowering"):
                row["contract_binding"] = "bound"
            witness = r.get("witness",{})
            accepted = isinstance(witness, dict) and (witness.get("verdict") == "accepted" or
                       witness.get("functions", {}).get(c["function"], {}).get("verdict") == "accepted")
            row["source_level_receipt"] = (attempt.returncode == 0 and r.get("status") in
                ("verified","verified_with_trust","verified_provider") and bool(r.get("source_correspondence")) and accepted)
            reason = r.get("reason")
            if reason and ("contract declaration binding failed" in reason or "unsupported configured lowering:" in reason):
                # The configured plugin calls bindContracts before the shared lowerer.
                row["contract_binding"] = "bound" if "unsupported configured lowering:" in reason else "refused"
                row["cfg_construction"] = "refused" if row["contract_binding"] == "bound" else "not_run"
                row.update(source_correspondence="not_run",native_ownership="not_run",independent_lean="not_run")
        row["refusal"] = reason or (c.get("contract_blocker") if not c.get("contract") else None)
        return row
    with ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(trial,selection["cases"]))
    if stamp() != before or digest(args.selection) != args.seal:
        raise ValueError("measurement inputs changed during evaluation")
    args.output.write_text(json.dumps(dict(selection_sha256=args.seal,verifier=before,rows=rows),indent=2)+"\n")


if __name__ == "__main__":
    main()
