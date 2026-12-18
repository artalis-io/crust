"""The compiled Lean reference: the identical Lean model executed as native code.

The reference model (formal/lean/ResourceCFG.lean and its imports) is the same Lean program whether it is
interpreted (`lean --run`) or compiled. Compilation changes how it executes, not what it computes:
- no definition, admission condition, algorithm, theorem or axiom changes;
- the native C++ kernel is not involved.

The compiled executable is built from the exact sources recorded in a pinned `lean_model` entry
(`lean_model.Model`), in four steps:

1. code generation: `lean -c <Module>.c <Module>.lean` for every module of the entry, dependencies first, with the
   entry's own compiled modules on the search path;
2. compilation: the toolchain's C driver, `leanc -c` with fixed flags (`COMPILE_FLAGS`);
3. linking:
   - Linux: the toolchain's own driver, `leanc`;
   - macOS: the platform linker (Apple ld64, through `xcrun clang++`) against the toolchain's static runtime
     libraries. The Lean 4.19.0 toolchain's bundled linker (ld64.lld) emits a `__DATA_CONST` segment without the
     `SG_READ_ONLY` flag, and dyld on macOS 26 refuses to load such an executable. Apple's ld64 is the supported
     linker of the platform;
4. identity: a canonical document binding every input and output, the executable's digest included. Its SHA-256 is
   the reference's identity.

The identity document binds:
- the reference format;
- the model entry's key and artifact digests (which bind the Lean toolchain and every module source);
- the code-generation command;
- every generated C file's digest;
- the C driver's identity and flags;
- the linker driver's and the linker's identities and flags;
- each runtime library's digest;
- the target triple and operating system;
- the executable's digest.

A reference is used only if all of these hold:
- its document's model key and artifact digests are the pinned model's;
- the executable's actual digest is the recorded one;
- for a release-pinned reference, the document's digest is the pinned one.

Anything else is refused as stale or mismatched. Built executables are stored by identity under
CRUST_LEAN_REFERENCE_CACHE (default ~/.cache/crust/lean-references), private (0700). An executable is never taken
from a path whose identity has not been verified at use.

Execution mode (CRUST_LEAN_REFERENCE_MODE): `compiled` (the default for routine reference replay) or `interpreted`
(`lean --run`, the original mode, always available). A release run builds one reference before the command and
pins it (CRUST_LEAN_REFERENCE_DIR, CRUST_LEAN_REFERENCE_PIN); see lean_model.release.

Reproducibility. The build inputs are fixed and recorded. Whether two builds produce byte-identical executables is
a separate, measured property: see docs/lean-reference.md.
"""
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

FORMAT = "crust-lean-reference/1"
COMPILE_FLAGS = ["-O3", "-DNDEBUG"]
# The libraries `leanc --print-ldflags` names for an executable, in its order.
RUNTIME_LIBRARIES = ["leancpp", "Init", "Std", "Lean", "leanrt", "Lake", "gmp", "uv"]
ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}


class ReferenceIdentityError(RuntimeError):
    """The compiled reference cannot be built, or a reference fails its identity checks."""


def _sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _out(cmd, env=None):
    return subprocess.run(cmd, capture_output=True, text=True, env=env or ENV, timeout=120).stdout.strip()


def mode():
    m = os.environ.get("CRUST_LEAN_REFERENCE_MODE", "compiled")
    if m not in ("compiled", "interpreted"):
        raise ReferenceIdentityError("CRUST_LEAN_REFERENCE_MODE must be 'compiled' or 'interpreted'")
    return m


def _toolchain(lean):
    prefix = Path(lean).resolve().parent.parent
    leanc = prefix / "bin/leanc"
    if not leanc.is_file():
        raise ReferenceIdentityError("the Lean toolchain has no leanc")
    return prefix, leanc


def _platform_compile_flags():
    """macOS: an explicit deployment target, the SDK's (the toolchain driver otherwise stamps 99.0)."""
    if platform.system() == "Darwin":
        return [f"-mmacosx-version-min={_out(['xcrun', '--show-sdk-version'])}"]
    return []


def _linker(prefix):
    """The link step's tools and flags, by platform."""
    system = platform.system()
    libs = [f"-l{n}" for n in RUNTIME_LIBRARIES]
    if system == "Darwin":
        driver = Path(_out(["xcrun", "-f", "clang++"]))
        ld = Path(_out(["xcrun", "-f", "ld"]))
        flags = ["-isysroot", _out(["xcrun", "--show-sdk-path"]), *_platform_compile_flags(),
                 "-L", str(prefix / "lib/lean"), "-L", str(prefix / "lib"), *libs]
        identity = {"driver": str(driver), "driver_version": _out([str(driver), "--version"]).splitlines()[0],
                    "driver_sha256": _sha(driver), "linker": str(ld),
                    "linker_version": subprocess.run([str(ld), "-v"], capture_output=True, text=True,
                                                     env=ENV).stderr.strip().splitlines()[0],
                    "linker_sha256": _sha(ld), "sdk": _out(["xcrun", "--show-sdk-version"]),
                    "reason": "Apple ld64: the Lean 4.19.0 toolchain's ld64.lld output is refused by dyld on macOS 26 "
                              "(__DATA_CONST without SG_READ_ONLY)"}
        return [str(driver)], flags, identity
    if system == "Linux":
        leanc = prefix / "bin/leanc"
        identity = {"driver": "leanc (toolchain)", "driver_sha256": _sha(leanc),
                    "driver_ldflags": _out([str(leanc), "--print-ldflags"])}
        return [str(leanc)], [], identity
    raise ReferenceIdentityError("no supported link configuration for " + system)


def _model_inputs(model):
    inputs = model.provenance["inputs"]
    return {"key": model.key, "artifacts": dict(model.digests),
            "modules": [{"name": m["name"], "source_sha256": m["source_sha256"]} for m in inputs["modules"]],
            "toolchain": {k: inputs["toolchain"][k] for k in ("version", "lean_sha256", "library_sha256")}}


def build(lean, model, out, formal=None):
    """Build the compiled reference of `model` into the empty directory `out`; returns its identity document."""
    prefix, leanc = _toolchain(lean)
    if formal is None:
        formal = Path(__file__).resolve().parents[2] / "formal/lean"
    out = Path(out)
    work = out / "build"
    work.mkdir(parents=True)
    modules = [m["name"] for m in model.provenance["inputs"]["modules"]]
    timings = {}
    start = time.monotonic()
    generated = {}
    for name in modules:
        # A shared cache entry carries its exact sources; a private clone (a check's or a release's scratch copy)
        # carries only the compiled artifacts, so its sources come from the model source directory. Either way the
        # source used must have the digest the model records.
        source = Path(model.path) / "sources" / f"{name}.lean"
        if not source.is_file():
            source = Path(formal) / f"{name}.lean"
        shutil.copyfile(source, work / f"{name}.lean")
        if _sha(work / f"{name}.lean") != model.source_sha256(name):
            raise ReferenceIdentityError(f"the model entry's source of {name} is not the recorded one")
        run = subprocess.run([str(lean), "-c", f"{name}.c", f"{name}.lean"], cwd=work, capture_output=True, text=True,
                             env=dict(ENV, LEAN_PATH=str(model.path)), timeout=7200)
        if run.returncode != 0:
            raise ReferenceIdentityError(f"code generation failed for {name}: {run.stderr[-500:]}")
        generated[name] = _sha(work / f"{name}.c")
    timings["codegen_seconds"] = round(time.monotonic() - start, 1)
    start = time.monotonic()
    objects = []
    for name in modules:
        run = subprocess.run([str(leanc), "-c", *COMPILE_FLAGS, *_platform_compile_flags(), f"{name}.c", "-o",
                              f"{name}.o"], cwd=work,
                             capture_output=True, text=True, env=ENV, timeout=7200)
        if run.returncode != 0:
            raise ReferenceIdentityError(f"compilation failed for {name}: {run.stderr[-500:]}")
        objects.append(f"{name}.o")
    timings["compile_seconds"] = round(time.monotonic() - start, 1)
    start = time.monotonic()
    driver, flags, link_identity = _linker(prefix)
    executable = out / "reference"
    run = subprocess.run([*driver, *objects, *flags, "-o", str(executable)], cwd=work, capture_output=True,
                         text=True, env=ENV, timeout=3600)
    if run.returncode != 0:
        raise ReferenceIdentityError(f"link failed: {run.stderr[-500:]}")
    timings["link_seconds"] = round(time.monotonic() - start, 1)
    libraries = {}
    for n in RUNTIME_LIBRARIES:
        found = [p for d in ("lib/lean", "lib") for p in [prefix / d / f"lib{n}.a"] if p.is_file()]
        libraries[n] = _sha(found[0]) if found else None
    document = {
        "format": FORMAT,
        "model": _model_inputs(model),
        "codegen": {"command": "lean -c <Module>.c <Module>.lean (LEAN_PATH = the model entry)",
                    "lean_sha256": _sha(lean), "generated_c_sha256": generated},
        "compile": {"driver": "leanc -c (toolchain)", "driver_sha256": _sha(leanc),
                    "flags": COMPILE_FLAGS + _platform_compile_flags(),
                    "cflags": _out([str(leanc), "--print-cflags"]).replace(str(prefix), "<toolchain>")},
        "link": {**{k: (v.replace(str(prefix), "<toolchain>") if isinstance(v, str) else v)
                    for k, v in link_identity.items()},
                 "flags": [f.replace(str(prefix), "<toolchain>") for f in flags],
                 "runtime_libraries_sha256": libraries},
        "target": {"system": platform.system(), "machine": platform.machine(),
                   "triple": _out([str(leanc), "-dumpmachine"]) or None,
                   "os_release": platform.release()},
        "executable_sha256": _sha(executable),
    }
    shutil.rmtree(work)
    (out / "identity.json").write_text(json.dumps(document, indent=2, sort_keys=True) + "\n")
    (out / "build-times.json").write_text(json.dumps(timings, indent=2, sort_keys=True) + "\n")
    return document


class Reference:
    def __init__(self, directory, document):
        self.directory, self.document = Path(directory), document
        self.executable = self.directory / "reference"
        self.digest = hashlib.sha256(_canonical(document)).hexdigest()

    def receipt(self):
        """Additive provenance for receipts: how the reference model executed."""
        d = self.document
        return {"mode": "compiled", "format": d["format"], "identity_sha256": self.digest,
                "model_key": d["model"]["key"], "executable_sha256": d["executable_sha256"],
                "target": d["target"], "link": {k: d["link"].get(k) for k in ("driver_version", "linker_version")}}


def verify(directory, model, pin=None):
    """The reference in `directory`, if it is the compiled form of `model`; refuses stale or mismatched references."""
    directory = Path(directory)
    try:
        document = json.loads((directory / "identity.json").read_text())
    except (OSError, ValueError) as error:
        raise ReferenceIdentityError(f"no readable reference identity: {error}")
    reference = Reference(directory, document)
    if document.get("format") != FORMAT:
        raise ReferenceIdentityError("reference format differs")
    if document["model"]["key"] != model.key or document["model"]["artifacts"] != dict(model.digests):
        raise ReferenceIdentityError("stale compiled reference: built from another model")
    if not reference.executable.is_file() or _sha(reference.executable) != document["executable_sha256"]:
        raise ReferenceIdentityError("compiled reference executable differs from its recorded digest")
    if pin is not None and reference.digest != pin:
        raise ReferenceIdentityError("compiled reference is not the pinned one")
    return reference


def cache_root():
    configured = os.environ.get("CRUST_LEAN_REFERENCE_CACHE")
    base = Path(configured) if configured else Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / \
        "crust/lean-references"
    return Path(os.path.abspath(base))


def _entry_key(lean, model):
    prefix, _ = _toolchain(lean)
    _, flags, link = _linker(prefix)
    return hashlib.sha256(_canonical({"format": FORMAT, "model": _model_inputs(model),
                                      "compile": COMPILE_FLAGS + _platform_compile_flags(),
                                      "link": {**link, "flags": flags}, "system": platform.system(),
                                      "machine": platform.machine()})).hexdigest()


def resolve(lean, model):
    """The compiled reference for `model`: the release-pinned one, or the cached one (built if absent)."""
    pinned = os.environ.get("CRUST_LEAN_REFERENCE_DIR")
    if pinned:
        return verify(pinned, model, os.environ.get("CRUST_LEAN_REFERENCE_PIN") or None)
    root = cache_root()
    mask = os.umask(0o077)
    try:
        root.mkdir(parents=True, exist_ok=True, mode=0o700)
    finally:
        os.umask(mask)
    if root.stat().st_uid != os.geteuid() or root.stat().st_mode & 0o077:
        raise ReferenceIdentityError("reference cache directory is not private to the verifier")
    entry = root / _entry_key(lean, model)
    if entry.exists():
        return verify(entry, model)
    staging = Path(tempfile.mkdtemp(prefix=".build.", dir=root))
    try:
        build(lean, model, staging)
        try:
            staging.rename(entry)
        except OSError:
            shutil.rmtree(staging, ignore_errors=True)   # another builder published first
    except BaseException:
        shutil.rmtree(staging, ignore_errors=True)
        raise
    return verify(entry, model)


def run(lean, model, folder, args, env, timeout):
    """Run the reference model's CLI on `args` in `folder`, in the configured execution mode.

    Returns (CompletedProcess, execution record). The interpreted mode is the original `lean --run Run.lean`."""
    if mode() == "interpreted":
        runner = Path(folder) / "Run.lean"
        if not runner.exists():
            runner.write_text("import ResourceCFG\n")
        result = subprocess.run([str(lean), "--run", str(runner), *map(str, args)], cwd=folder, env=env,
                                capture_output=True, text=True, timeout=timeout)
        return result, {"mode": "interpreted"}
    reference = resolve(lean, model)
    result = subprocess.run([str(reference.executable), *map(str, args)], cwd=folder, env=dict(ENV),
                            capture_output=True, text=True, timeout=timeout)
    return result, reference.receipt()


def main():
    import argparse
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from lean_model import model_directory
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--lean", required=True, type=Path)
    sub = cli.add_subparsers(dest="command", required=True)
    sub.add_parser("path", help="build if needed; print the verified reference directory and identity digest")
    b = sub.add_parser("build", help="build into an empty directory (no cache); print the identity document")
    b.add_argument("out", type=Path)
    args = cli.parse_args()
    model = model_directory(args.lean, ("ResourceCFG",))
    if args.command == "build":
        args.out.mkdir(parents=True, exist_ok=False)
        print(json.dumps(build(args.lean, model, args.out), indent=2, sort_keys=True))
    else:
        reference = resolve(args.lean, model)
        print(reference.directory, reference.digest)


if __name__ == "__main__":
    main()
