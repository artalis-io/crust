"""Measure the sealed additional F1 cohort using a copied verifier manifest."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("adoption", HERE.parent / "corpus/run.py")
adoption = importlib.util.module_from_spec(spec)
spec.loader.exec_module(adoption)
PIN = "302bd56b3d8c295dbe6411316c82218797a3d29569b5ad3373146f35dd736247"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("snapshot", "hull", "clang", "system", "output"):
        parser.add_argument("--" + key, type=lambda s: Path(s).resolve(), required=True)
    args = parser.parse_args()
    cohort = HERE / "cohort.json"
    if adoption.digest(cohort) != PIN:
        raise ValueError("holdout membership changed")
    data = json.loads(cohort.read_bytes())
    original = set()
    for previous in ("corpus", "holdout_next"):
        rows = json.loads((HERE.parent / previous / "cohort.json").read_bytes())["cases"]
        original.update(row["function"] for row in rows)
    if any(row["function"] in original for row in data["cases"]):
        raise ValueError("duplicate holdout target")
    manifest = {p.relative_to(args.snapshot).as_posix():p for p in args.snapshot.rglob("*")
                if p.is_file() and "__pycache__" not in p.parts}
    stamp = adoption.stamp(manifest)
    sys.path.insert(0, str(args.snapshot / "src/admission"))
    rows = []
    with tempfile.TemporaryDirectory() as work:
        stage = Path(work)
        origin = stage / "origin"
        adoption.archive(args.hull, data["hull_revision"],
                         ["vendor/log.c", "vendor/sh_json", "vendor/sh_arena"], origin)
        for item in data["cases"]:
            src = origin / item["source"]
            if adoption.digest(src) != item["sha256"]:
                raise ValueError("changed source")
            includes = [src.parent, origin / "vendor/sh_arena"]
            # This harness reuses the established corpus source-designation probe.
            adoption.native_profile = lambda row, profile: (includes, "")
            trial = stage / item["function"]
            trial.mkdir()
            start = time.monotonic()
            adoption.checked([args.clang, "--no-default-config", "-std=c11",
                              "-isystem", args.system, *(word for path in includes for word in ("-I", path)),
                              "-c", src, "-o", trial / "native.o"])
            native_ms = round(1000 * (time.monotonic() - start))
            verdict = adoption.annotation(args, trial, args.snapshot, item, src)
            rows.append(dict(function=item["function"], project=item["project"],
                             native="compiled_object", native_ms=native_ms, **verdict))
    if adoption.stamp(manifest) != stamp:
        raise ValueError("frozen engine changed")
    args.output.write_text(json.dumps(dict(selection_sha256=PIN, engine_sha256=stamp["sha256"],
                                           compiler_sha256=adoption.digest(args.clang), rows=rows),
                                      indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
