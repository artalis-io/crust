"""Measure the independently selected second cohort against a single verifier snapshot."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import time

HERE = Path(__file__).resolve().parent
MODULE = importlib.util.spec_from_file_location("adoption_corpus", HERE.parent / "corpus/run.py")
baseline = importlib.util.module_from_spec(MODULE)
MODULE.loader.exec_module(baseline)


def measure(args, cohort):
    harness_files = [Path(__file__), Path(baseline.__file__)]
    harness = {p.name if p == Path(__file__) else "original_corpus/" + p.name:
               baseline.digest(p) for p in harness_files}
    selection = args.cohort.read_bytes()
    if hashlib.sha256(selection).hexdigest() != "f37f242032cae4a65c86c6b8abb9efc782f315a97dc14098fd8658a69f0dea92":
        raise ValueError("preselected holdout changed")
    old = json.loads((HERE.parent / "corpus/cohort.json").read_bytes())
    original = {(row["project"], row["function"]) for row in old["cases"]}
    if any((row["project"], row["function"]) in original for row in cohort["cases"]):
        raise ValueError("holdout overlaps original corpus")
    with tempfile.TemporaryDirectory() as work:
        stage = Path(work)
        hull, keel = args.hull, args.keel
        args.keel, args.hull = stage / "keel", stage / "hull"
        baseline.archive(keel, cohort["revisions"]["Keel"], ["src","include"], args.keel)
        baseline.archive(hull, cohort["revisions"]["Hull"],
                         ["src","include","vendor/sh_arena","vendor/lua","vendor/stb","vendor/miniz"], args.hull)
        submodule = baseline.checked(["git","-C",hull,"rev-parse",cohort["revisions"]["Hull"]+":vendor/keel"]).strip()
        baseline.archive(hull / "vendor/keel", submodule, ["include"], args.hull / "vendor/keel")
        natives = {}
        for row in cohort["cases"]:
            src = getattr(args, row["root"]) / row["source"]
            if baseline.digest(src) != row["sha256"]:
                raise ValueError(f"source pin mismatch for {row['function']}")
            inc, prefix = baseline.native_profile(row, args)
            unit, obj = stage / "native.c", stage / "trial.o"
            unit.write_bytes(prefix.encode() + src.read_bytes())
            cmd = [args.clang,"--no-default-config","-std=c11","-isystem",args.system,
                   *(w for path in [src.parent,*inc] for w in ("-I",path)),
                   "-c",unit,"-o",obj]
            start = time.monotonic()
            baseline.checked(cmd)
            natives[row["function"]] = {"status":"compiled_object", "ms":round((time.monotonic()-start)*1000),
                                        "target_symbols_checked":False}
        baseline.COHORT = args.cohort
        baseline.run(args, cohort)
        report = json.loads(args.output.read_bytes())
        for row in report["trials"]:
            row["native_c11"] = natives[row["function"]]
        if report["cohort_sha256"] != hashlib.sha256(selection).hexdigest():
            raise ValueError("corpus identity mismatch")
        if args.expected_engine and report["frozen"]["sha256"] != args.expected_engine:
            raise ValueError("wrong engine for the requested comparison")
        report["qualification_harness"] = harness
        if [baseline.digest(p) for p in harness_files] != list(harness.values()):
            raise ValueError("qualification harness changed during measurement")
        args.output.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("build","keel","hull","clang","system","lean","output"):
        parser.add_argument("--"+key, type=Path, required=True)
    parser.add_argument("--cohort", type=Path, default=HERE / "cohort.json")
    parser.add_argument("--lean-runtime", type=Path)
    parser.add_argument("--expected-engine")
    args = parser.parse_args()
    for key, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, key, value.resolve())
    args.curl = None
    measure(args, json.loads(args.cohort.read_bytes()))


if __name__ == "__main__":
    main()
