"""Measure a preselected cohort on one digest-bound copy of the complete general engine."""
import argparse
import hashlib
import json
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tarfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
COHORT = HERE / "cohort.json"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def call(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=300, **kwargs)


def checked(cmd):
    r = call(cmd)
    if r.returncode:
        raise RuntimeError(r.stderr or r.stdout)
    return r.stdout


def files(args):
    groups = ["src/kernel", "src/frontend", "src/admission", "src/contracts", "src/package",
              "include", "formal/lean", "cmake"]
    source = {"CMakeLists.txt": REPO / "CMakeLists.txt"}
    for group in groups:
        for path in sorted((REPO / group).rglob("*")):
            if path.is_file() and path.suffix in {".py", ".cpp", ".hpp", ".h", ".lean", ".txt", ".cmake", ".in"}:
                source[path.relative_to(REPO).as_posix()] = path
    for name in ("src/frontend/crust", "src/frontend/crust.h", "src/kernel/crust-ir",
                 "src/admission/libcrust-admission-audit.so"):
        source["bin/" + Path(name).name] = args.build / name
    return source


def stamp(mapping):
    rows = {name: digest(file) for name, file in sorted(mapping.items())}
    return {"sha256": hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest(),
            "files": rows}


def native_profile(item, args):
    p = item["project"]
    if p == "Keel":
        return [args.keel / "include", args.keel / "src"], ""
    if p == "Hull":
        return [args.hull / d for d in ("include", "src", "vendor/lua", "vendor/keel/include",
                                         "vendor/sh_arena")], ""
    if p == "stb_image":
        return [args.hull / "vendor/stb"], "#define STB_IMAGE_IMPLEMENTATION\n"
    if p == "miniz":
        return [args.hull / "vendor/miniz"], ""
    raise ValueError(p)


def target_offset(args, src, fn, includes):
    # One full translation with the normal target headers must contain the selected
    # definition. JSON filtering may return separate objects for declarations.
    cmd = [args.clang, "--no-default-config", "-x", "c", "-std=c11", "-fsyntax-only",
           "-isystem", args.system, *(word for d in includes for word in ("-I", d)),
           "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter", "-Xclang", fn, src]
    text = checked(cmd).strip()
    starts = []
    decoder = json.JSONDecoder()
    while text:
        decl, end = decoder.raw_decode(text)
        if (decl.get("kind") == "FunctionDecl" and decl.get("name") == fn and
                any(node["kind"] == "CompoundStmt" for node in decl.get("inner", []))):
            loc = decl["range"]["begin"]
            starts.append(loc.get("expansionLoc", loc)["offset"])
        text = text[end:].lstrip()
    if len(starts) != 1:
        raise ValueError(f"{fn}: expected one actual definition, found {len(starts)}")
    return starts[0]


def annotation(args, work, frozen, row, src):
    """Run the actual annotation frontend and independently record packaged AST admission."""
    inc, prefix = native_profile(row, args)
    inc = list(dict.fromkeys([src.parent, *inc]))
    unit = work / "unit.c"
    raw = prefix.encode() + src.read_bytes()
    unit.write_bytes(raw)
    offset = target_offset(args, unit, row["function"], inc)
    annotated = work / "designated.c"
    # Preserve the entire primary file. Keep direct sibling dependencies available
    # even to the narrower annotation frontend (which has its own include rules).
    for header in src.parent.glob("*.h"):
        shutil.copyfile(header, work / header.name)
    annotated.write_bytes(b'#include "crust.h"\n' + raw[:offset] + b"CR_VERIFIED " + raw[offset:])
    t0 = time.monotonic()
    run = call([frozen / "bin/crust", "check", annotated])
    elapsed = round((time.monotonic() - t0) * 1000)
    if run.stdout.strip():
        entries = json.loads(run.stdout)
        verdict, = [v for v in entries if v["function"] == row["function"]]
        status, reason = verdict["status"], verdict.get("message", "")
    else:
        status, reason = "unsupported", run.stderr.strip()
        if run.returncode != 2 or not reason.startswith(("CR901:", "CR902:")):
            raise RuntimeError(f"unclassified annotation frontend failure: {run}")
    # Running the general contract frontend's actual AST admission on the same
    # genuine function distinguishes a TU/header refusal from a body-level limit.
    from translation import Translation
    tx = Translation(args.clang, [unit], inc, [], [args.system])
    try:
        try:
            tx.parse(unit, frozen / "bin/libcrust-admission-audit.so", [row["function"]],
                     resource_operands=True)
            audit = {"status": "operands_audited", "events": tx.audit_events[str(unit.resolve())][row["function"]]}
        except ValueError as exc:
            audit = {"status": "unsupported", "reason": clean(str(exc), work)}
    finally:
        tx.close()
    return dict(result=status, reason=clean(reason, work), verification_ms=elapsed,
                proof_status="no independent ownership witness", upstream_edits=0,
                source_designations=1, proposed_contracts=[], assumed_contracts=[],
                actual_c11_definition="parsed", ast_admission=audit, engine="general annotation frontend")


def clean(reason, root):
    return str(reason).replace(str(root), "<trial>")


def contract(args, frozen, src, client, overlay, inc, expect_pass):
    cmd = [sys.executable, "-B", frozen / "src/contracts/check.py",
           "--source", src, "--client", client, "--contracts", overlay, "--system", args.system,
           "--clang", args.clang, "--kernel", frozen / "bin/crust-ir",
           "--audit", frozen / "bin/libcrust-admission-audit.so", "--lean", args.lean,
           *(w for d in inc for w in ("-I", d))]
    start = time.monotonic()
    r = call(cmd)
    elapsed = round(1000 * (time.monotonic() - start))
    if r.returncode not in (0, 1, 2):
        raise RuntimeError(r.stderr or r.stdout)
    d = json.loads(r.stdout)
    if r.returncode == 0 and not expect_pass:
        raise RuntimeError("previously unsupported package admitted; review complete intended obligations before promotion")
    if d.get("reason", "").startswith("Clang rejected production TU") and "fatal error:" in d["reason"]:
        raise RuntimeError("unusable qualification TU: " + d["reason"])
    return d, elapsed


def linked(args, frozen, table, row, src):
    hts = row["mode"] == "acquired"
    suite = REPO / ("tests/g3/hts" if hts else "tests/g2")
    overlay = suite / ("contract.json" if hts else "contracts.json")
    key = row["mode"]
    if key not in table:
        table[key] = contract(args, frozen, src, suite / "client.c", overlay, [src.parent], True)
    d, ms = table[key]
    base = dict(verification_ms=ms, timing_scope="all functions in this linked invocation",
                assumed_contracts=d.get("trusted", {}), source_designations=0, upstream_edits=0,
                contract_sha256=digest(overlay), proposed_contracts=json.loads(overlay.read_bytes()),
                engine="general declarative resource CFG")
    if d["status"] != "verified_with_trust":
        return dict(base, result=d["status"], reason=d.get("reason"), proof_status="no independent witness")
    if hts:
        assert row["function"] in d["definitions"] and row["function"] in d["native_operands"]
        role = "composed_client"
    else:
        role, = [k for k, v in d["established"].items() if v["function"] == row["function"]]
    w = d["independent_witness_checking"]["functions"][role]
    return dict(base, result="conditional_call_site" if hts else "verified_with_trust",
                reason=d.get("scope") if hts else "restricted public package assumptions",
                proof_status=w["verdict"], proof_role=role, cfg_sha256=w["graph_sha256"],
                arithmetic=w["graph_arithmetic"]["all_cfg_arithmetic_obligations"],
                witness_bytes=len(w["facts"].encode()))


def refusal(args, work, frozen, row, src):
    mode = row["mode"]
    if mode == "closed":
        # Reuse the acquisition probe unchanged. Allow its driver to be a wrapper
        # only to inject the paths to the immutable engine copy under test.
        driver = work / "driver.py"
        driver.write_text("#!" + sys.executable + "\nimport os,sys\n" +
            "os.execv(sys.executable, [sys.executable, '-B'," + repr(str(frozen / "src/contracts/check.py")) +
            ",'--clang'," + repr(str(args.clang)) + ",'--kernel'," + repr(str(frozen / "bin/crust-ir")) +
            ",'--audit'," + repr(str(frozen / "bin/libcrust-admission-audit.so")) + ",*sys.argv[1:]])\n")
        driver.chmod(0o755)
        script = REPO / "tests/g3/hts/construction/probe_closed.py"
        start = time.monotonic()
        text = checked([sys.executable, script, "--driver", driver, "--system", args.system])
        elapsed = round(1000 * (time.monotonic() - start))
        report = json.loads(text.split("Conditional allocation overlay:", 1)[1])
        proposal = {"fixture": "tests/g3/hts/construction/probe_closed.py", "sha256": digest(script)}
    elif mode == "keel-contract":
        sys.path.insert(0, str(REPO / "tests/g3"))
        sys.path.insert(0, str(REPO / "tests/g2"))
        from review_adoption import overlay, TARGETS
        proposed = overlay("keel", TARGETS["keel"])
        client = work / "client.c"
        client.write_text(TARGETS["keel"]["client"])
        c = work / "contract.json"
        c.write_text(json.dumps(proposed))
        report, elapsed = contract(args, frozen, src, client, c,
                                    [args.keel / "include", args.keel / "src"], False)
        proposal = proposed
    else:
        fixture = REPO / "tests/ownership_adoption/curl"
        provider = args.curl / "lib/dynbuf.c"
        client = work / "production.c"
        client.write_bytes(b'#include "profile.h"\n' + provider.read_bytes() + b'\n' + src.read_bytes())
        proposed = json.loads((fixture / "effects.json").read_bytes())
        proposed["entry"] = row["function"]
        c = work / "contract.json"
        c.write_text(json.dumps(proposed))
        report, elapsed = contract(args, frozen, provider, client, c,
                                   [args.curl / "lib", args.curl / "include", fixture], False)
        proposal = proposed
    return dict(result=report["status"], reason=clean(report["reason"], work),
                proof_status="no independent witness", proposed_contracts=proposal,
                upstream_edits=0, source_designations=0, assumed_contracts=[],
                verification_ms=elapsed, engine="general declarative resource CFG")


def archive(checkout, revision, paths, dest):
    """Select the declared upstream revision even when its live worktree advances."""
    blob = subprocess.check_output(["git", "-C", checkout, "archive", revision, *paths])
    dest.mkdir(parents=True, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(blob)) as members:
        members.extractall(dest, filter="data")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "keel", "hull", "curl", "clang", "system", "lean", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--lean-runtime", type=Path, help="underlying lean executable when --lean is a SHA-checked module cache")
    args = parser.parse_args()
    for name in vars(args):
        if getattr(args, name) is not None:
            setattr(args, name, getattr(args, name).resolve())
    with tempfile.TemporaryDirectory() as snapshots:
        inputs = Path(snapshots)
        cohort = json.loads(COHORT.read_bytes())
        revisions = cohort["revisions"]
        hull, keel = args.hull, args.keel
        args.keel, args.hull = inputs / "keel", inputs / "hull"
        archive(keel, revisions["Keel"], ["src", "include"], args.keel)
        archive(hull, revisions["Hull"], ["src", "include", "vendor/sh_arena", "vendor/miniz",
                "vendor/lua", "vendor/stb"], args.hull)
        submodule = checked(["git", "-C", hull, "rev-parse", revisions["Hull"] + ":vendor/keel"]).strip()
        archive(hull / "vendor/keel", submodule, ["include"], args.hull / "vendor/keel")
        run(args, cohort)


def run(args, cohort):
    roots = dict(repo=REPO, keel=args.keel, hull=args.hull, curl=args.curl)
    for item in cohort["cases"]:
        if digest(roots[item["root"]] / item["source"]) != item["sha256"]:
            raise ValueError(f"source differs from preselected function {item['function']}")
    sources = files(args)
    before = stamp(sources)
    binaries = {"clang": args.clang, "lean_launcher": args.lean, "python": Path(sys.executable)}
    if args.lean_runtime:
        binaries["lean_runtime"] = args.lean_runtime
        for filename in ("Ownership.olean", "ResourceCFG.olean", "cache.json", "Run.lean"):
            binaries[filename] = args.lean.parent / filename
        cache = json.loads(binaries["cache.json"].read_bytes())
        for module in ("Ownership", "ResourceCFG"):
            assert cache[module] == [digest(REPO / f"formal/lean/{module}.lean"),
                                     digest(binaries[module + ".olean"])]
    elif args.lean.name != "lean":
        raise ValueError("specify --lean-runtime for the pinned module-cache launcher")
    tools = {name: digest(path) for name, path in binaries.items()}
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        frozen = base / "engine"
        for name, path in sources.items():
            dest = frozen / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, dest)
            dest.chmod(dest.stat().st_mode & ~0o222)
        copied = {name: frozen / name for name in sources}
        assert stamp(copied) == before
        sys.path.insert(0, str(frozen / "src/admission"))
        table, results = {}, []
        for i, item in enumerate(cohort["cases"]):
            work = base / f"case{i}"
            work.mkdir()
            src = roots[item["root"]] / item["source"]
            if item["mode"] in ("linked", "acquired"):
                r = linked(args, frozen, table, item, src)
            elif item["mode"] == "annotation":
                r = annotation(args, work, frozen, item, src)
            else:
                r = refusal(args, work, frozen, item, src)
            results.append({**item, **r})
            print(item["project"], item["function"], r["result"], flush=True)
        if stamp(copied) != before or stamp(sources) != before or tools != {
                name: digest(path) for name, path in binaries.items()}:
            raise RuntimeError("candidate changed during frozen trial")
    summary = {}
    for kind, trials in (("all", results),
                         ("known", [r for r in results if r["project"] not in cohort["holdouts"]]),
                         ("holdout", [r for r in results if r["project"] in cohort["holdouts"]])):
        summary[kind] = {"attempted": len(trials), "whole_function_with_trust": sum(
            r["result"] == "verified_with_trust" for r in trials), "conditional_call_site": sum(
            r["result"] == "conditional_call_site" for r in trials), "unsupported": sum(
            r["result"] == "unsupported" for r in trials), "rejected": sum(r["result"] == "rejected" for r in trials)}
    report = {"cohort_sha256": digest(COHORT), "frozen": before, "tool_sha256": tools,
              "compiler": checked([args.clang, "--version"]).splitlines()[0],
              "target": checked([args.clang, "-print-effective-triple"]).strip(),
              "lean": checked([args.lean, "--version"]).strip(), "summary": summary, "trials": results}
    args.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
