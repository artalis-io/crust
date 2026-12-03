"""Compile the general Lean model once per exact model version and reuse it.

The cache stores compiled .olean artifacts only. It never stores verification
results: every graph, witness and certificate is still checked by a fresh Lean
process against the imported model.

Identity. An entry is addressed by the SHA-256 of a canonical JSON document
holding
  * the format version of this cache;
  * the Lean toolchain: `lean --version`, the executable's contents, and every
    library .olean and shared runtime library the toolchain ships;
  * the compile procedure: command template, environment and options;
  * every model module in the transitive import closure of the requested roots,
    in dependency order, with the SHA-256 of its exact source and its imports;
  * the toolchain modules those sources import.
Paths, file names, timestamps and repository revisions are not part of it.

Publication. A missing entry is built under an exclusive per-key lock in a
staging directory beside the cache, from a staged copy of the hashed sources.
The completed directory is renamed into place in one step, so a reader sees
either no entry or a complete one. A reused entry is rejected unless its
recorded inputs equal the recomputed inputs and every artifact matches its
recorded digest.

Modes (CRUST_LEAN_MODEL_MODE):
  shared  reuse or publish the entry under CRUST_LEAN_MODEL_CACHE (default
          ~/.cache/crust/lean-models);
  clean   compile a private copy into the caller's scratch directory; nothing
          is read from or written to the shared cache.
`python3 lean_model.py --lean LEAN --rebuild` discards and recompiles an entry.
"""
import argparse
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

FORMAT = "crust-lean-model/1"
FORMAL = Path(__file__).resolve().parents[2] / "formal/lean"
TOOLCHAIN_ROOTS = ("Init", "Std", "Lean", "Lake")
COMPILE_TIMEOUT = 900
_toolchains = {}


class ModelIdentityError(RuntimeError):
    """The artifact identity cannot be established, or an artifact does not match it."""


def _file_sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _imports(source):
    """Module names imported by a Lean 4 header (comments and blank lines allowed)."""
    names, text, i = [], source, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise ModelIdentityError("unterminated comment in a Lean header")
            continue
        end = text.find("\n", i)
        end = len(text) if end < 0 else end
        line = text[i:end].strip()
        i = end + 1
        if not line or line.startswith("--"):
            continue
        if line == "prelude":
            raise ModelIdentityError("prelude modules are not supported")
        words = line.split("--", 1)[0].split()
        if words[:1] != ["import"]:
            break
        if len(words) < 2 or any(not w.replace(".", "").replace("_", "").isalnum() for w in words[1:]):
            raise ModelIdentityError("unsupported import line: " + line)
        names.extend(words[1:])
    return names


def toolchain(lean):
    """Content identity of the Lean executable and every library it can load."""
    try:
        lean = Path(lean).resolve(strict=True)
    except OSError as error:
        raise ModelIdentityError(f"cannot identify the Lean toolchain: {error}") from error
    if lean in _toolchains:
        return _toolchains[lean]
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    try:
        version = subprocess.run([lean, "--version"], env=env, text=True, capture_output=True,
                                 timeout=30, check=True).stdout.strip()
        libdir = Path(subprocess.run([lean, "--print-libdir"], env=env, text=True, capture_output=True,
                                     timeout=30, check=True).stdout.strip()).resolve(strict=True)
        prefix = Path(subprocess.run([lean, "--print-prefix"], env=env, text=True, capture_output=True,
                                     timeout=30, check=True).stdout.strip()).resolve(strict=True)
    except (OSError, subprocess.SubprocessError) as error:
        raise ModelIdentityError(f"cannot identify the Lean toolchain: {error}") from error
    if not version:
        raise ModelIdentityError("Lean reported no version")
    library, count = hashlib.sha256(), 0
    for path in sorted(libdir.rglob("*")):
        if path.is_file() and (path.suffix == ".olean" or
                               (path.parent == libdir and path.suffix in (".dylib", ".so", ".dll"))):
            library.update(_canonical([str(path.relative_to(libdir)), _file_sha(path)]))
            count += 1
    if not count:
        raise ModelIdentityError("the Lean toolchain ships no libraries")
    binary = prefix / "bin/lean"
    identity = {"version": version, "executable_sha256": _file_sha(lean),
                "prefix_lean_sha256": _file_sha(binary) if binary.is_file() else None,
                "library_sha256": library.hexdigest(), "library_files": count}
    _toolchains[lean] = (identity, libdir)
    return identity, libdir


def _closure(roots, formal, libdir):
    """Model modules in dependency order, plus the toolchain modules they import."""
    order, seen, active, external = [], {}, set(), set()

    def visit(name):
        if name in seen:
            return
        if name in active:
            raise ModelIdentityError("cyclic model imports through " + name)
        path = formal / (name.replace(".", "/") + ".lean")
        if not path.is_file() or "." in name:
            if name.split(".")[0] in TOOLCHAIN_ROOTS and (libdir / (name.replace(".", "/") + ".olean")).is_file():
                external.add(name)
                return
            raise ModelIdentityError(f"cannot resolve import {name}: neither a top-level model source "
                                     "nor a toolchain module")
        active.add(name)
        data = path.read_bytes()
        imports = _imports(data.decode())
        for dep in imports:
            visit(dep)
        active.discard(name)
        seen[name] = data
        order.append({"name": name, "source_sha256": hashlib.sha256(data).hexdigest(), "imports": imports})

    for root in roots:
        visit(root)
    return order, sorted(external), seen


COMPILE = {"command": ["<lean>", "-o", "<module>.olean", "<module>.lean"],
           "cwd": "<staged sources>",
           "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": "<artifact directory>",
                   "TMPDIR": "<private temporary directory>"},
           "options": []}


def identity(lean, roots=("ResourceCFG",), formal=FORMAL):
    tool, libdir = toolchain(lean)
    modules, external, sources = _closure(tuple(roots), Path(formal).resolve(), libdir)
    inputs = {"format": FORMAT, "toolchain": tool, "compile": COMPILE, "modules": modules,
              "toolchain_imports": external}
    return hashlib.sha256(_canonical(inputs)).hexdigest(), inputs, sources


def cache_root():
    configured = os.environ.get("CRUST_LEAN_MODEL_CACHE")
    if configured:
        return Path(configured).resolve()
    base = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(base).resolve() / "crust/lean-models"


class Model:
    def __init__(self, path, key, provenance):
        self.path, self.key, self.provenance = path, key, provenance

    def source_sha256(self, module):
        return next(m["source_sha256"] for m in self.provenance["inputs"]["modules"] if m["name"] == module)

    def __str__(self):
        return str(self.path)


def _artifacts(directory):
    return {p.name: _file_sha(p) for p in sorted(directory.glob("*.olean"))}


def _validate(directory, key, inputs):
    try:
        provenance = json.loads((directory / "provenance.json").read_bytes())
    except (OSError, ValueError) as error:
        raise ModelIdentityError(f"model artifact {directory} has no readable provenance: {error}") from error
    if provenance.get("key") != key or provenance.get("inputs") != inputs:
        raise ModelIdentityError(f"model artifact {directory} was built from different inputs")
    expected = {m["name"] + ".olean" for m in inputs["modules"]}
    recorded = provenance.get("artifacts", {})
    if set(recorded) != expected or _artifacts(directory) != recorded:
        raise ModelIdentityError(f"model artifact {directory} does not match its recorded digests")
    for module in inputs["modules"]:
        staged = directory / "sources" / (module["name"] + ".lean")
        if not staged.is_file() or _file_sha(staged) != module["source_sha256"]:
            raise ModelIdentityError(f"model artifact {directory} lost its source of {module['name']}")
    return Model(directory, key, provenance)


def _fsync(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _build(lean, key, inputs, sources, directory):
    """Compile every module from a staged copy of exactly the hashed sources."""
    staged = directory / "sources"
    scratch = directory / ".tmp"
    staged.mkdir(parents=True)
    scratch.mkdir()
    for module in inputs["modules"]:
        data = sources[module["name"]]
        if hashlib.sha256(data).hexdigest() != module["source_sha256"]:
            raise ModelIdentityError("model source changed while it was identified")
        target = staged / (module["name"] + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(directory), "TMPDIR": str(scratch)}
    timings = {}
    for module in inputs["modules"]:
        start = time.monotonic()
        name = module["name"]
        run = subprocess.run([Path(lean).resolve(), "-o", directory / (name + ".olean"), name + ".lean"],
                             cwd=staged, env=env, capture_output=True, text=True, timeout=COMPILE_TIMEOUT)
        if run.returncode or not (directory / (name + ".olean")).is_file():
            raise ModelIdentityError(f"compiling {name} failed: " + (run.stdout + run.stderr)[-2000:])
        timings[name] = round(time.monotonic() - start, 3)
    shutil.rmtree(scratch)
    provenance = {"key": key, "inputs": inputs, "artifacts": _artifacts(directory),
                  "compile_seconds": timings, "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                  "note": "built_at and compile_seconds are informational and not part of the identity"}
    (directory / "provenance.json").write_bytes(json.dumps(provenance, indent=2, sort_keys=True).encode() + b"\n")
    for path in [*directory.rglob("*")]:
        if path.is_file():
            path.chmod(0o444)
            _fsync(path)
    return provenance


def _discard(path):
    for p in [path, *path.rglob("*")]:
        if p.is_dir():
            p.chmod(0o700)
    shutil.rmtree(path)


@contextlib.contextmanager
def _locked(root, key):
    locks = root / ".locks"
    locks.mkdir(parents=True, exist_ok=True)
    with open(locks / (key + ".lock"), "a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def shared(lean, roots=("ResourceCFG",), *, rebuild=False, formal=FORMAL):
    key, inputs, sources = identity(lean, roots, formal)
    root = cache_root()
    entry = root / key
    if not rebuild and entry.is_dir():
        return _validate(entry, key, inputs)
    with _locked(root, key):
        if entry.is_dir():
            if not rebuild:
                return _validate(entry, key, inputs)
            trash = root / ".trash"
            trash.mkdir(exist_ok=True)
            retired = Path(tempfile.mkdtemp(prefix=key + ".", dir=trash))
            os.rename(entry, retired / "entry")
            _discard(retired)
        staging = root / ".staging"
        staging.mkdir(exist_ok=True)
        work = Path(tempfile.mkdtemp(prefix=key + ".", dir=staging))
        try:
            _build(lean, key, inputs, sources, work)
            os.rename(work, entry)
            (entry / "sources").chmod(0o555)
            entry.chmod(0o555)
            _fsync(root)
        except BaseException:
            if work.exists():
                _discard(work)
            raise
    return _validate(entry, key, inputs)


def model_directory(lean, roots=("ResourceCFG",), *, scratch=None, formal=FORMAL):
    """Return the compiled model for these roots, honouring CRUST_LEAN_MODEL_MODE."""
    mode = os.environ.get("CRUST_LEAN_MODEL_MODE", "shared")
    if mode == "shared":
        return shared(lean, roots, formal=formal)
    if mode != "clean":
        raise ModelIdentityError("CRUST_LEAN_MODEL_MODE must be 'shared' or 'clean'")
    if scratch is None:
        raise ModelIdentityError("clean model mode requires a private scratch directory")
    key, inputs, sources = identity(lean, roots, formal)
    directory = Path(tempfile.mkdtemp(prefix="lean-model.", dir=scratch))
    _build(lean, key, inputs, sources, directory)
    return _validate(directory, key, inputs)


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--lean", required=True, type=Path)
    cli.add_argument("--module", action="append", help="root module (default ResourceCFG)")
    cli.add_argument("--rebuild", action="store_true", help="discard the shared entry and compile it again")
    cli.add_argument("--key", action="store_true", help="print the identity without compiling")
    cli.add_argument("--provenance", action="store_true", help="print the entry's provenance")
    args = cli.parse_args()
    roots = tuple(args.module or ("ResourceCFG",))
    if args.key:
        key, inputs, _ = identity(args.lean, roots)
        print(json.dumps({"key": key, "inputs": inputs}, indent=2, sort_keys=True))
        return
    model = shared(args.lean, roots, rebuild=args.rebuild)
    print(json.dumps(model.provenance, indent=2, sort_keys=True) if args.provenance else model.path)


if __name__ == "__main__":
    try:
        main()
    except ModelIdentityError as error:
        sys.exit(f"lean_model: {error}")
