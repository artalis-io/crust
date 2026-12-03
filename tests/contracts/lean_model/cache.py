"""Exercise the shared compiled-model cache on a small two-module model.

Uses the real Lean toolchain and the production cache code with a private
model directory and cache root, so every case is fast and isolated:
identity, invalidation, reuse, refusal of altered or partial artifacts,
concurrent builders, clean mode and reproducible rebuilds.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "src/contracts"))
import lean_model  # noqa: E402
from lean_model import ModelIdentityError, identity, model_directory, shared  # noqa: E402

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--lean", required=True, type=Path)
args = cli.parse_args()
LEAN = args.lean.resolve()
checks = []


def check(label, ok):
    checks.append(label)
    if not ok:
        raise SystemExit("FAILED: " + label)


def refused(label, action, needle):
    try:
        action()
    except ModelIdentityError as error:
        check(label, needle in str(error))
    else:
        check(label, False)


def write_model(folder, base="def base : Nat := 41\n", top=None):
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Base.lean").write_text("-- a comment before imports\n" + base)
    (folder / "Top.lean").write_text(top or "import Base\n\ndef main : IO Unit := IO.println (base + 1)\n")
    (folder / "Unrelated.lean").write_text("def unrelated := 0\n")
    return folder


def run_top(model, scratch):
    runner = Path(scratch) / "Run.lean"
    runner.write_text("import Top\n")
    out = subprocess.run([LEAN, "--run", runner], env={"PATH": "/usr/bin:/bin", "LEAN_PATH": str(model.path)},
                         capture_output=True, text=True, timeout=120)
    return out.stdout.strip()


with tempfile.TemporaryDirectory() as work:
    work = Path(work).resolve()
    formal = write_model(work / "formal")
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(work / "cache")
    os.environ.pop("CRUST_LEAN_MODEL_MODE", None)

    # Identity: transitive, content-addressed, independent of path and timestamps.
    key, inputs, _ = identity(LEAN, ("Top",), formal)
    check("closure lists dependencies first", [m["name"] for m in inputs["modules"]] == ["Base", "Top"])
    check("toolchain imports recorded", inputs["toolchain_imports"] == [])
    os.utime(formal / "Base.lean", (1, 1))
    (formal / "Unrelated.lean").write_text("def unrelated := 1\n")
    check("timestamps and unrelated files do not change identity", identity(LEAN, ("Top",), formal)[0] == key)
    moved = write_model(work / "elsewhere")
    check("identity is independent of the source location", identity(LEAN, ("Top",), moved)[0] == key)
    changed = write_model(work / "changed", base="def base : Nat := 99\n")
    check("a dependency change invalidates the root", identity(LEAN, ("Top",), changed)[0] != key)
    check("the dependency's own identity also changes",
          identity(LEAN, ("Base",), changed)[0] != identity(LEAN, ("Base",), formal)[0])
    reordered = write_model(work / "toplevel", top="import Base\n\ndef main : IO Unit := IO.println (base + 2)\n")
    check("a root change invalidates the root", identity(LEAN, ("Top",), reordered)[0] != key)
    missing = write_model(work / "missing", top="import Absent\n")
    refused("an unresolvable import is refused", lambda: identity(LEAN, ("Top",), missing), "cannot resolve import")
    cyclic = write_model(work / "cyclic", base="import Top\n")
    refused("cyclic imports are refused", lambda: identity(LEAN, ("Top",), cyclic), "cyclic")
    refused("an unidentifiable toolchain is refused", lambda: identity(work / "no-lean", ("Top",), formal),
            "toolchain")

    # Publication and reuse.
    model = shared(LEAN, ("Top",), formal=formal)
    check("published under its key", model.path == work / "cache" / key and model.key == key)
    check("compiled model runs", run_top(model, work) == "42")
    check("artifacts are read-only", all(not os.access(p, os.W_OK) for p in model.path.glob("*.olean")))
    built = model.provenance["built_at"], (model.path / "Top.olean").stat().st_ino
    again = shared(LEAN, ("Top",), formal=moved)
    check("an identical model elsewhere reuses the entry",
          (again.provenance["built_at"], (again.path / "Top.olean").stat().st_ino) == built)
    other = shared(LEAN, ("Top",), formal=changed)
    check("a changed model gets its own entry", other.path != model.path and run_top(other, work) == "100")
    check("no staging residue", not any((work / "cache" / ".staging").iterdir()))

    # Altered artifacts are refused explicitly and never silently rebuilt.
    target = model.path / "Base.olean"
    model.path.chmod(0o755)
    target.chmod(0o644)
    original = target.read_bytes()
    target.write_bytes(original + b"\0")
    refused("an altered artifact is refused", lambda: shared(LEAN, ("Top",), formal=formal), "recorded digests")
    target.write_bytes(original)
    provenance = model.path / "provenance.json"
    provenance.chmod(0o644)
    record = json.loads(provenance.read_text())
    saved = provenance.read_text()
    record["inputs"]["modules"][0]["source_sha256"] = "0" * 64
    provenance.write_text(json.dumps(record))
    refused("provenance for different inputs is refused", lambda: shared(LEAN, ("Top",), formal=formal),
            "different inputs")
    provenance.write_text(saved)
    extra = model.path / "Extra.olean"
    extra.write_bytes(b"")
    refused("an unexpected artifact is refused", lambda: shared(LEAN, ("Top",), formal=formal), "recorded digests")
    extra.unlink()
    check("restored entry validates", shared(LEAN, ("Top",), formal=formal).provenance["built_at"] == built[0])

    # A failed compilation publishes nothing.
    broken = write_model(work / "broken", base="def base : Nat := \n")
    refused("a failing compilation is reported", lambda: shared(LEAN, ("Top",), formal=broken), "compiling Base failed")
    check("a failed build is not published", not (work / "cache" / identity(LEAN, ("Top",), broken)[0]).exists())
    check("a failed build leaves no staging residue", not any((work / "cache" / ".staging").iterdir()))

    # Concurrent jobs on an empty cache compile once and all see the same entry.
    counter = work / "count.log"
    wrapper = work / "bin/lean"
    wrapper.parent.mkdir()
    wrapper.write_text(f'#!/bin/sh\ncase "$1" in -o) echo build >> "{counter}";; esac\nexec "{LEAN}" "$@"\n')
    wrapper.chmod(0o755)
    racers = write_model(work / "racers", base="def base : Nat := 7\n")
    job = (f"import sys; sys.path.insert(0, {str(ROOT / 'src/contracts')!r}); import lean_model; "
           f"print(lean_model.shared({str(wrapper)!r}, ('Top',), formal=__import__('pathlib').Path({str(racers)!r})).path)")
    env = dict(os.environ, CRUST_LEAN_MODEL_CACHE=str(work / "race-cache"))
    jobs = [subprocess.Popen([sys.executable, "-c", job], env=env, stdout=subprocess.PIPE, text=True) for _ in range(4)]
    paths = {j.communicate(timeout=600)[0].strip() for j in jobs}
    check("concurrent jobs succeed", all(j.returncode == 0 for j in jobs))
    check("concurrent jobs share one entry", len(paths) == 1)
    check("concurrent jobs compile each module once", counter.read_text().split() == ["build", "build"])

    # Clean mode never reads or writes the shared cache.
    os.environ["CRUST_LEAN_MODEL_MODE"] = "clean"
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(work / "unused-cache")
    scratch = work / "scratch"
    scratch.mkdir()
    private = model_directory(LEAN, ("Top",), scratch=scratch, formal=formal)
    check("clean mode builds inside the scratch directory", scratch in private.path.parents)
    check("clean mode leaves the shared cache untouched", not (work / "unused-cache").exists())
    check("clean mode reproduces the shared artifacts",
          private.provenance["artifacts"] == model.provenance["artifacts"] and private.key == model.key)
    refused("clean mode requires a scratch directory", lambda: model_directory(LEAN, ("Top",), formal=formal),
            "scratch")
    os.environ["CRUST_LEAN_MODEL_MODE"] = "other"
    refused("an unknown mode is refused", lambda: model_directory(LEAN, ("Top",), scratch=scratch, formal=formal),
            "must be")
    os.environ.pop("CRUST_LEAN_MODEL_MODE")

    # Rebuild discards the entry and reproduces identical artifacts.
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(work / "cache")
    rebuilt = shared(LEAN, ("Top",), formal=formal, rebuild=True)
    check("rebuild reproduces identical artifacts",
          rebuilt.provenance["artifacts"] == model.provenance["artifacts"] and rebuilt.path == model.path)
    check("rebuild leaves no retired residue", not any((work / "cache" / ".trash").iterdir()))

print(f"{len(checks)} model cache checks passed")
