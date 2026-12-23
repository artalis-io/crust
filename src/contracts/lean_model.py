"""Compile the general Lean model once per exact model version and reuse it safely.

The cache stores compiled .olean artifacts only. It never stores verification
results: every graph, witness and certificate is still checked by a fresh Lean
process against the imported model.

Identity. An entry is addressed by the SHA-256 of a canonical JSON document:
the cache format; the Lean toolchain (version; the toolchain binary
`<prefix>/bin/lean`, which must be the `lean` given and is the binary that
compiles; every file in `bin/`, every shared library in the binary's rpath
directories `lib/` and `lib/lean/`, and every library .olean); the compile
procedure; every model module in the
transitive import closure, dependencies first, with the SHA-256 of its exact
source and its imports; and the toolchain modules those sources import. Paths,
file names, timestamps and revisions are not part of it.

Filesystem policy (see docs/lean-model-cache.md):
  * the cache root and its control directories are private (0700) and every
    path component from / is checked with lstat: directories must be owned by
    root or the verifier, carry no access-granting ACL and not be writable by
    others (sticky ancestors excepted); a symlink is followed only if its own
    directory is trusted;
  * an entry is opened through directory file descriptors with O_NOFOLLOW; it
    must contain exactly the module .olean files, provenance.json and sources/,
    as regular single-link files owned by the verifier and not writable by
    others;
  * a check never consumes the shared entry by pathname: the artifacts are
    cloned from the validated descriptors into a private directory inside the
    caller's private scratch directory, and the clone, the file Lean actually
    loads, is hashed and compared with the recorded and pinned digests;
  * readers hold a shared lock while opening and cloning; publication and
    rebuild replacement hold the exclusive lock, so they wait for readers.
    A rebuild must reproduce the published artifacts' actual bytes; an
    explicitly rebuilt damaged entry is replaced atomically and logged.

Modes (CRUST_LEAN_MODEL_MODE): `shared` (default; CRUST_LEAN_MODEL_CACHE,
default ~/.cache/crust/lean-models) or `clean` (compile a private copy into the
caller's scratch directory; the shared cache is not used).
CRUST_LEAN_MODEL_PIN=key:digest[,key:digest...] pins the artifact digests for a
run; CRUST_LEAN_MODEL_COMPILE_TIMEOUT (seconds, default 2400) bounds each module
compilation. `lean_model.py --lean LEAN release -- CMD...` runs CMD against a
fresh private cache built once and pinned for that run.
"""
import argparse
import contextlib
import ctypes
import errno
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time

FORMAT = "crust-lean-model/2"
FORMAL = Path(__file__).resolve().parents[2] / "formal/lean"
TOOLCHAIN_ROOTS = ("Init", "Std", "Lean", "Lake")
DEFAULT_TIMEOUT = 2400
DIR_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
FILE_FLAGS = os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC
_toolchains = {}


class ModelIdentityError(RuntimeError):
    """The artifact identity cannot be established, or an artifact or path fails the policy."""


def _uid():
    return os.geteuid()


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def _hash_fd(fd):
    h, offset = hashlib.sha256(), 0
    while True:
        chunk = os.pread(fd, 1 << 20, offset)
        if not chunk:
            return h.hexdigest()
        h.update(chunk)
        offset += len(chunk)


def _read_fd(fd):
    parts, offset = [], 0
    while True:
        chunk = os.pread(fd, 1 << 20, offset)
        if not chunk:
            return b"".join(parts)
        parts.append(chunk)
        offset += len(chunk)


# ---------------------------------------------------------------- path policy

_libc = ctypes.CDLL(None, use_errno=True)
ACL_TYPE_EXTENDED, ACL_FIRST_ENTRY, ACL_NEXT_ENTRY, ACL_EXTENDED_ALLOW = 0x100, 0, -1, 1
_acl_api = all(hasattr(_libc, f) for f in ("acl_get_fd_np", "acl_get_link_np", "acl_get_entry",
                                           "acl_get_tag_type", "acl_free"))
if _acl_api:
    _libc.acl_get_fd_np.argtypes = [ctypes.c_int, ctypes.c_int]
    _libc.acl_get_fd_np.restype = ctypes.c_void_p
    _libc.acl_get_link_np.argtypes = [ctypes.c_char_p, ctypes.c_int]
    _libc.acl_get_link_np.restype = ctypes.c_void_p
    _libc.acl_get_entry.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_void_p)]
    _libc.acl_get_tag_type.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_int)]
    _libc.acl_free.argtypes = [ctypes.c_void_p]


def _darwin_allow_acl(fd, path):
    """macOS extended ACL: True if any allow entry exists (deny-only ACLs grant nothing)."""
    if not _acl_api:
        raise ModelIdentityError("the macOS ACL interface is unavailable; permissions cannot be established")
    ctypes.set_errno(0)
    acl = _libc.acl_get_fd_np(fd, ACL_TYPE_EXTENDED) if fd is not None else \
        _libc.acl_get_link_np(os.fsencode(path), ACL_TYPE_EXTENDED)
    if not acl:
        err = ctypes.get_errno()
        if err in (errno.ENOENT, 0):
            return False
        state = "unsupported" if err in (errno.ENOTSUP, errno.EOPNOTSUPP) else "unreadable"
        raise ModelIdentityError(f"cannot establish the permissions of {path or 'an open file'}: "
                                 f"ACL {state} ({os.strerror(err)})")
    try:
        entry, which = ctypes.c_void_p(), ACL_FIRST_ENTRY
        while _libc.acl_get_entry(acl, which, ctypes.byref(entry)) == 0:
            tag = ctypes.c_int()
            if _libc.acl_get_tag_type(entry, ctypes.byref(tag)) != 0 or tag.value == ACL_EXTENDED_ALLOW:
                return True
            which = ACL_NEXT_ENTRY
        return False
    finally:
        _libc.acl_free(acl)


POSIX_ACL_ACCESS, POSIX_ACL_DEFAULT = "system.posix_acl_access", "system.posix_acl_default"
ACL_USER_OBJ, ACL_GROUP_OBJ, ACL_OTHER = 0x01, 0x04, 0x20
# Local filesystems whose permission model is mode bits plus POSIX ACLs exposed as
# system.posix_acl_* (statfs f_type magic). Any other type (network, FUSE, overlay,
# pseudo filesystems) is refused: its effective permissions cannot be established here.
LINUX_FILESYSTEMS = {0xEF53: "ext4", 0x58465342: "xfs", 0x9123683E: "btrfs", 0x01021994: "tmpfs"}


def _linux_filesystem(fd=None, path=None):
    """The statfs f_type magic of the filesystem holding an object."""
    buffer = ctypes.create_string_buffer(256)
    ctypes.set_errno(0)
    rc = _libc.fstatfs(fd, buffer) if fd is not None else _libc.statfs(os.fsencode(path), buffer)
    if rc != 0:
        raise ModelIdentityError(f"cannot establish the filesystem of {path or 'an open file'}: "
                                 f"{os.strerror(ctypes.get_errno())}")
    return ctypes.c_long.from_buffer(buffer).value   # f_type is the first (long) field of struct statfs


def linux_acl_state(*, fd=None, path=None):
    """Classify a Linux object's ACL: absent, extended, unreadable or unsupported, with a detail.

    A POSIX access ACL is extended when it has any entry other than the owner,
    owning-group and other entries; a default (inheritable) ACL counts as
    extended, and so does any other system.* attribute (NFSv4, CIFS/SMB and
    other ACL schemes), which this code does not interpret. Objects on a
    filesystem outside LINUX_FILESYSTEMS are unsupported.
    """
    magic = _linux_filesystem(fd=fd, path=path)
    if magic not in LINUX_FILESYSTEMS:
        return "unsupported", f"filesystem type {magic:#x} is not a qualified local filesystem"
    try:
        names = os.listxattr(fd) if fd is not None else os.listxattr(path, follow_symlinks=False)
    except OSError as error:
        unsupported = error.errno in (errno.ENOTSUP, errno.EOPNOTSUPP)
        return ("unsupported" if unsupported else "unreadable"), os.strerror(error.errno)
    other = [n for n in names if n.startswith("system.") and n not in (POSIX_ACL_ACCESS, POSIX_ACL_DEFAULT)]
    if other:
        return "extended", "uninterpreted access attribute " + ", ".join(sorted(other))
    if POSIX_ACL_DEFAULT in names:
        return "extended", "inheritable default POSIX ACL"
    if POSIX_ACL_ACCESS in names:
        try:
            data = os.getxattr(fd, POSIX_ACL_ACCESS) if fd is not None else \
                os.getxattr(path, POSIX_ACL_ACCESS, follow_symlinks=False)
        except OSError as error:
            return "unreadable", os.strerror(error.errno)
        if len(data) < 4 or (len(data) - 4) % 8 or int.from_bytes(data[:4], "little") != 2:
            return "unreadable", "malformed POSIX ACL"
        tags = {int.from_bytes(data[i:i + 2], "little") for i in range(4, len(data), 8)}
        if tags - {ACL_USER_OBJ, ACL_GROUP_OBJ, ACL_OTHER}:
            return "extended", "extended POSIX ACL entries"
    return "absent", ""


def _allow_acl(*, fd=None, path=None):
    """True if an ACL may grant access beyond the mode bits; raises when that cannot be established."""
    if sys.platform == "darwin":
        return _darwin_allow_acl(fd, path)
    if sys.platform.startswith("linux"):
        state, detail = linux_acl_state(fd=fd, path=path)
        if state == "absent":
            return False
        if state == "extended":
            return True
        raise ModelIdentityError(f"cannot establish the permissions of {path or 'an open file'}: "
                                 f"ACL {state} ({detail})")
    raise ModelIdentityError(f"ACL inspection is not implemented on {sys.platform}; permissions cannot be established")


def _trusted_owner(st):
    return st.st_uid in (0, _uid())


def secure_directory(path, what, *, private=False, root_owned=False):
    """Walk an absolute path component by component and return its real path.

    Every directory must be owned by root or the verifier, carry no allow ACL,
    and not be writable by group or others unless it is a sticky ancestor. A
    symlink is followed only when owned by root or the verifier; its containing
    directory has already passed the same test, so others cannot retarget it.
    After the whole path is consumed, the final directory must be owned by the
    verifier (or root, when `root_owned`), not writable by others and, when
    private, not accessible to others at all.
    """
    path = Path(os.path.abspath(path))
    parts, current, hops = list(path.parts[1:]), Path("/"), 0
    st = os.lstat("/")
    if not stat.S_ISDIR(st.st_mode) or st.st_uid != 0:
        raise ModelIdentityError("the filesystem root is not trusted")
    while parts:
        part = parts.pop(0)
        if part in ("", "."):
            continue
        if part == "..":
            current = current.parent
            continue
        candidate = current / part
        try:
            st = os.lstat(candidate)
        except OSError as error:
            raise ModelIdentityError(f"{what}: cannot inspect {candidate}: {error}") from error
        if stat.S_ISLNK(st.st_mode):
            hops += 1
            if hops > 32 or not _trusted_owner(st):
                raise ModelIdentityError(f"{what}: untrusted symlink {candidate}")
            target = Path(os.readlink(candidate))
            parts = list(target.parts[1:] if target.is_absolute() else target.parts) + parts
            if target.is_absolute():
                current = Path("/")
            continue
        if not stat.S_ISDIR(st.st_mode):
            raise ModelIdentityError(f"{what}: {candidate} is not a directory")
        if not _trusted_owner(st):
            raise ModelIdentityError(f"{what}: {candidate} is not owned by root or the verifier")
        if st.st_mode & 0o022 and not st.st_mode & stat.S_ISVTX:
            raise ModelIdentityError(f"{what}: {candidate} is writable by other users")
        if _allow_acl(path=candidate):
            raise ModelIdentityError(f"{what}: {candidate} has an access-granting (extended) ACL")
        current = candidate
    st = os.lstat(current)
    if st.st_uid != _uid() and not (root_owned and st.st_uid == 0):
        raise ModelIdentityError(f"{what}: {current} is not owned by the verifier")
    if st.st_mode & 0o022:
        raise ModelIdentityError(f"{what}: {current} is writable by other users")
    if private and st.st_mode & 0o077:
        raise ModelIdentityError(f"{what}: {current} is not private")
    return current


def _private_dir(parent_fd, name):
    """Create (or open) a private control directory under an open directory."""
    try:
        os.mkdir(name, 0o700, dir_fd=parent_fd)
    except FileExistsError:
        pass
    fd = os.open(name, DIR_FLAGS, dir_fd=parent_fd)
    try:
        _check_fd(fd, directory=True, private=True, what=name)
    except BaseException:
        os.close(fd)
        raise
    return fd


def _check_fd(fd, *, directory, what, private=False, single_link=True):
    st = os.fstat(fd)
    if directory != stat.S_ISDIR(st.st_mode) or (not directory and not stat.S_ISREG(st.st_mode)):
        raise ModelIdentityError(f"{what} has the wrong file type")
    if st.st_uid != _uid():
        raise ModelIdentityError(f"{what} is not owned by the verifier")
    if st.st_mode & 0o022:
        raise ModelIdentityError(f"{what} is writable by other users")
    if private and st.st_mode & 0o077:
        raise ModelIdentityError(f"{what} is not private")
    if not directory and single_link and st.st_nlink != 1:
        raise ModelIdentityError(f"{what} has additional hard links")
    if _allow_acl(fd=fd):
        raise ModelIdentityError(f"{what} has an access-granting (extended) ACL")
    return st


@contextlib.contextmanager
def _opened(name, flags, dir_fd=None, what=None):
    try:
        fd = os.open(name, flags, dir_fd=dir_fd)
    except OSError as error:
        if error.errno in (errno.ELOOP, errno.EMLINK, errno.ENOTDIR):
            raise ModelIdentityError(f"{what or name} is a symlink or not of the expected type") from error
        raise ModelIdentityError(f"cannot open {what or name}: {error}") from error
    try:
        yield fd
    finally:
        os.close(fd)


def _open_or_create(name, dir_fd, flags):
    """Open a file under a directory descriptor, creating it if needed.

    Concurrent O_CREAT opens of the same new name through a directory
    descriptor can fail with ENOENT on this host, so open existing files
    without O_CREAT and create with O_EXCL, retrying the race.
    """
    flags |= os.O_NOFOLLOW | os.O_CLOEXEC
    for _ in range(1000):
        try:
            return os.open(name, flags, dir_fd=dir_fd)
        except FileNotFoundError:
            pass
        try:
            return os.open(name, flags | os.O_CREAT | os.O_EXCL, 0o600, dir_fd=dir_fd)
        except (FileExistsError, FileNotFoundError):
            continue
    raise ModelIdentityError(f"cannot open or create {name}")


@contextlib.contextmanager
def _flock(dir_fd, name, mode):
    fd = _open_or_create(name, dir_fd, os.O_RDWR)
    try:
        _check_fd(fd, directory=False, what="lock " + name)
        fcntl.flock(fd, mode)
        yield
    finally:
        os.close(fd)


# ------------------------------------------------------------------- identity

def _imports(source):
    """Module names imported by a Lean 4 module header.

    Whitespace, line comments and nested block comments may appear anywhere in
    the header, including indented, and an import may continue onto the next
    line. The header ends at the first token that is not `import`.
    """
    n, pos = len(source), [0]

    def token():
        i = pos[0]
        while i < n:
            if source[i].isspace():
                i += 1
            elif source.startswith("--", i):
                j = source.find("\n", i)
                i = n if j < 0 else j + 1
            elif source.startswith("/-", i):
                depth, i = 1, i + 2
                while depth and i < n:
                    if source.startswith("/-", i):
                        depth, i = depth + 1, i + 2
                    elif source.startswith("-/", i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
                if depth:
                    raise ModelIdentityError("unterminated comment in a Lean header")
            else:
                j = i
                while j < n and not source[j].isspace() and not source.startswith(("--", "/-"), j):
                    j += 1
                pos[0] = j
                return source[i:j]
        pos[0] = n
        return None

    names = []
    while (word := token()) is not None:
        if word == "prelude":
            raise ModelIdentityError("prelude modules are not supported")
        if word != "import":
            break
        name = token()
        if name is None or name == "runtime" or not all(
                p and (p[0].isalpha() or p[0] == "_") and p.replace("_", "").replace("'", "").isalnum()
                for p in name.split(".")):
            raise ModelIdentityError(f"unsupported import: {name}")
        names.append(name)
    return names


def _run_text(cmd, cwd=None):
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    return subprocess.run(cmd, env=env, cwd=cwd, text=True, capture_output=True, timeout=60, check=True).stdout.strip()


def _secure_executable(path):
    """Vet every hop from `path` to the executable before anything runs it.

    Each hop's directory passes the path policy (so no hop can be repointed by
    others), each symlink is owned by root or the verifier, and the final file
    is owned by root or the verifier, not writable by others and has no allow
    ACL. Callers later execute `path`, which follows exactly this chain.
    """
    current = Path(os.path.abspath(path))
    for _ in range(33):
        directory = secure_directory(current.parent, "Lean executable directory", root_owned=True)
        current = directory / current.name
        try:
            st = os.lstat(current)
        except OSError as error:
            raise ModelIdentityError(f"cannot identify the Lean toolchain: {error}") from error
        if stat.S_ISLNK(st.st_mode):
            if not _trusted_owner(st):
                raise ModelIdentityError(f"untrusted symlink {current}")
            target = Path(os.readlink(current))
            current = Path(os.path.abspath(target if target.is_absolute() else directory / target))
            continue
        with _opened(current, FILE_FLAGS, what="Lean executable") as fd:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode) or not _trusted_owner(st) or st.st_mode & 0o022 or _allow_acl(fd=fd):
                raise ModelIdentityError(f"the Lean executable {current} is writable by others or not trusted")
        return current
    raise ModelIdentityError(f"too many symlinks from {path}")


UNSAFE_ENV = ("DYLD_", "LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT", "GLIBC_TUNABLES", "LEAN_SYSROOT", "LEAN_CC")


def toolchain(lean, formal=FORMAL):
    """Identity of the toolchain that compiles the model and runs every check.

    The given `lean` must be the toolchain binary itself, `<prefix>/bin/lean`
    (no wrapper or proxy), it must report the same prefix from the model
    directory and from the caller's directory, and the environment must not
    redirect the dynamic loader or the toolchain. The identity covers the
    binaries in `bin/`, every shared library in the binary's rpath directories
    (`lib/` and `lib/lean/`) and every library `.olean`.
    """
    leaked = sorted(k for k in os.environ if k.startswith(UNSAFE_ENV))
    if leaked:
        raise ModelIdentityError("environment variables can change the Lean that runs: " + ", ".join(leaked))
    if ".." in Path(lean).parts:
        # abspath collapses ".." textually; the kernel applies it after symlinks.
        raise ModelIdentityError("the Lean executable path must not contain '..'")
    given = Path(os.path.abspath(lean))
    _secure_executable(given)
    try:
        prefix = Path(_run_text([given, "--print-prefix"], cwd=formal)).resolve(strict=True)
        here = Path(_run_text([given, "--print-prefix"])).resolve(strict=True)
        if prefix != here:
            raise ModelIdentityError("the Lean executable selects different toolchains in different directories")
        binary = prefix / "bin/lean"
        if given.resolve(strict=True) != binary.resolve(strict=True) or os.path.islink(binary):
            raise ModelIdentityError(f"{given} is not the toolchain binary {binary}; wrappers and proxies are refused")
        if prefix in _toolchains:
            return _toolchains[prefix]
        libdir = Path(_run_text([binary, "--print-libdir"])).resolve(strict=True)
        version = _run_text([binary, "--version"])
    except (OSError, subprocess.SubprocessError) as error:
        raise ModelIdentityError(f"cannot identify the Lean toolchain: {error}") from error
    secure_directory(prefix, "Lean toolchain", root_owned=True)
    rpaths = {prefix / "lib", libdir}
    library, count = hashlib.sha256(), 0
    for path in sorted(prefix.rglob("*")):
        st = os.lstat(path)
        if not _trusted_owner(st):
            raise ModelIdentityError(f"Lean toolchain file {path} is not owned by root or the verifier")
        # A symlink's own mode bits are meaningless on Linux (always 0777); replacing
        # it requires writing its directory, which this walk also checks.
        if not stat.S_ISLNK(st.st_mode) and (st.st_mode & 0o022 or _allow_acl(path=path)):
            raise ModelIdentityError(f"Lean toolchain file {path} is writable by other users")
        if stat.S_ISLNK(st.st_mode):
            target = (path.parent / os.readlink(path)).resolve()
            if prefix not in target.parents:
                raise ModelIdentityError(f"Lean toolchain symlink {path} leaves the toolchain")
            continue
        loaded = stat.S_ISREG(st.st_mode) and (
            path.parent == prefix / "bin" or
            (path.parent in rpaths and re.search(r"\.(dylib|so|dll)(\.[0-9]+)*$", path.name)) or
            (path.is_relative_to(libdir) and path.suffix == ".olean"))
        if loaded:
            with _opened(path, FILE_FLAGS) as fd:
                library.update(_canonical([str(path.relative_to(prefix)), _hash_fd(fd)]))
            count += 1
    if not count:
        raise ModelIdentityError("the Lean toolchain ships no libraries")
    with _opened(binary, FILE_FLAGS, what="toolchain binary") as fd:
        binary_sha = _hash_fd(fd)
    identity = {"version": version, "lean_sha256": binary_sha, "library_sha256": library.hexdigest(),
                "library_files": count}
    _toolchains[prefix] = (identity, libdir, binary)
    return _toolchains[prefix]


def _closure(roots, formal, libdir):
    order, seen, active, external = [], {}, set(), set()

    def visit(name):
        if name in seen:
            return
        if name in active:
            raise ModelIdentityError("cyclic model imports through " + name)
        path = formal / (name.replace(".", "/") + ".lean")
        if name.split(".")[0] in TOOLCHAIN_ROOTS and path.exists():
            raise ModelIdentityError(f"model module {name} would shadow a toolchain module")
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
        order.append({"name": name, "source_sha256": _sha_bytes(data), "imports": imports})

    for root in roots:
        visit(root)
    return order, sorted(external), seen


COMPILE = {"command": ["<prefix>/bin/lean", "-o", "<module>.olean", "<module>.lean"],
           "cwd": "<staged sources>",
           "env": {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": "<artifact directory>",
                   "TMPDIR": "<private temporary directory>"},
           "options": []}


def identity(lean, roots=("ResourceCFG",), formal=FORMAL):
    formal = Path(formal).resolve()
    tool, libdir, _ = toolchain(lean, formal)
    modules, external, sources = _closure(tuple(roots), formal, libdir)
    inputs = {"format": FORMAT, "toolchain": tool, "compile": COMPILE, "modules": modules,
              "toolchain_imports": external}
    return _sha_bytes(_canonical(inputs)), inputs, sources


def artifact_digest(artifacts):
    return _sha_bytes(_canonical(artifacts))


def _pins():
    raw = os.environ.get("CRUST_LEAN_MODEL_PIN")
    if raw is None:
        return None
    pins = {}
    for item in filter(None, raw.split(",")):
        key, sep, digest = item.partition(":")
        if not sep or any(len(v) != 64 or v.strip("0123456789abcdef") for v in (key, digest)) or key in pins:
            raise ModelIdentityError("malformed CRUST_LEAN_MODEL_PIN")
        pins[key] = digest
    return pins


def _check_pin(key, artifacts):
    pins = _pins()
    if pins is None:
        return
    if key not in pins:
        raise ModelIdentityError(f"model identity {key[:12]}… is not pinned for this run")
    if pins[key] != artifact_digest(artifacts):
        raise ModelIdentityError(f"model artifacts {key[:12]}… do not match the pinned digests")


def _timeout():
    raw = os.environ.get("CRUST_LEAN_MODEL_COMPILE_TIMEOUT", str(DEFAULT_TIMEOUT))
    if not raw.isdecimal() or int(raw) <= 0:
        raise ModelIdentityError("CRUST_LEAN_MODEL_COMPILE_TIMEOUT must be a positive number of seconds")
    return int(raw)


# -------------------------------------------------------------- model handle

class Model:
    def __init__(self, path, key, provenance, mode, digests):
        self.path, self.key, self.provenance, self.mode, self.digests = path, key, provenance, mode, digests

    def source_sha256(self, module):
        return next(m["source_sha256"] for m in self.provenance["inputs"]["modules"] if m["name"] == module)

    def receipt(self):
        """Additive provenance for new receipts."""
        inputs = self.provenance["inputs"]
        return {"key": self.key, "mode": self.mode, "format": inputs["format"],
                "toolchain": {k: inputs["toolchain"][k] for k in ("version", "lean_sha256", "library_sha256")},
                "modules": [{"name": m["name"], "source_sha256": m["source_sha256"]} for m in inputs["modules"]],
                "artifacts": dict(self.digests), "artifacts_sha256": artifact_digest(self.digests)}

    def __str__(self):
        return str(self.path)


def cache_root():
    configured = os.environ.get("CRUST_LEAN_MODEL_CACHE")
    if configured:
        return Path(os.path.abspath(configured))
    base = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(os.path.abspath(base)) / "crust/lean-models"


def _open_root(create):
    root = cache_root()
    if create and not os.path.lexists(root):
        mask = os.umask(0o077)   # every created component private, whatever the caller's umask
        try:
            os.makedirs(root, mode=0o700, exist_ok=True)
        finally:
            os.umask(mask)
    real = secure_directory(root, "cache root", private=True)
    fd = os.open(real, DIR_FLAGS)
    try:
        _check_fd(fd, directory=True, private=True, what="cache root")
    except BaseException:
        os.close(fd)
        raise
    return real, fd


def _entry_contents(efd, key, inputs):
    """Validate an entry through its directory descriptor; return provenance and artifact names."""
    _check_fd(efd, directory=True, what=f"model entry {key[:12]}…")
    modules = [m["name"] for m in inputs["modules"]]
    artifacts = sorted(m + ".olean" for m in modules)
    names = set(os.listdir(efd))
    if names != set(artifacts) | {"provenance.json", "sources"}:
        raise ModelIdentityError(f"model entry {key[:12]}… has unexpected or missing files: "
                                 f"{sorted(names ^ (set(artifacts) | {'provenance.json', 'sources'}))}")
    with _opened("provenance.json", FILE_FLAGS, efd, "provenance.json") as fd:
        _check_fd(fd, directory=False, what="provenance.json")
        try:
            provenance = json.loads(_read_fd(fd))
        except ValueError as error:
            raise ModelIdentityError("unreadable model provenance") from error
    if not isinstance(provenance, dict) or provenance.get("key") != key or provenance.get("inputs") != inputs:
        raise ModelIdentityError(f"model entry {key[:12]}… was built from different inputs")
    if set(provenance.get("artifacts", {})) != set(artifacts):
        raise ModelIdentityError(f"model entry {key[:12]}… records the wrong artifacts")
    with _opened("sources", DIR_FLAGS, efd, "sources") as sfd:
        _check_fd(sfd, directory=True, what="sources")
        if set(os.listdir(sfd)) != {m + ".lean" for m in modules}:
            raise ModelIdentityError(f"model entry {key[:12]}… has unexpected source files")
        for module in inputs["modules"]:
            with _opened(module["name"] + ".lean", FILE_FLAGS, sfd) as fd:
                _check_fd(fd, directory=False, what="staged source")
                if _hash_fd(fd) != module["source_sha256"]:
                    raise ModelIdentityError(f"model entry {key[:12]}… lost its source of {module['name']}")
    return provenance, artifacts


_fclonefileat = getattr(_libc, "fclonefileat", None)
if _fclonefileat is not None:
    _fclonefileat.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint32]
    _fclonefileat.restype = ctypes.c_int


def _clone(src_fd, dst_dir_fd, name):
    """Copy an open file into a directory: an APFS clone where available, else a byte copy.

    Returns the (device, inode) of the file created, so the caller can confirm
    that the file it reopens and hashes is that file.
    """
    if _fclonefileat is not None and _fclonefileat(src_fd, dst_dir_fd, os.fsencode(name), 0) == 0:
        st = os.stat(name, dir_fd=dst_dir_fd, follow_symlinks=False)
        return st.st_dev, st.st_ino
    fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600, dir_fd=dst_dir_fd)
    try:
        offset = 0
        while chunk := os.pread(src_fd, 1 << 20, offset):
            view = memoryview(chunk)
            while view:
                view = view[os.write(fd, view):]
            offset += len(chunk)
        st = os.fstat(fd)
        return st.st_dev, st.st_ino
    finally:
        os.close(fd)


def _materialize(efd, artifacts, scratch, what):
    """Clone validated artifacts into a private directory and hash the clones Lean will load."""
    scratch = secure_directory(scratch, "scratch directory", private=True)
    private = Path(tempfile.mkdtemp(prefix="lean-model.", dir=scratch))
    digests, created = {}, {}
    with _opened(private, DIR_FLAGS, what="private model directory") as pfd:
        _check_fd(pfd, directory=True, private=True, what="private model directory")
        for name in artifacts:
            with _opened(name, FILE_FLAGS, efd, f"{what} {name}") as src:
                _check_fd(src, directory=False, what=f"{what} {name}")
                created[name] = _clone(src, pfd, name)
        for name in artifacts:
            with _opened(name, FILE_FLAGS, pfd, f"private {name}") as fd:
                st = _check_fd(fd, directory=False, what=f"private {name}")
                if (st.st_dev, st.st_ino) != created[name]:
                    raise ModelIdentityError(f"private {name} is not the file that was copied")
                os.fchmod(fd, 0o400)
                digests[name] = _hash_fd(fd)
    return private, digests


# ------------------------------------------------------------------- building

def _fsync_fd(fd):
    os.fsync(fd)


def _fsync(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _compile(binary, staged, directory, name, env):
    """One module compilation (a separate function so tests can observe or perturb it)."""
    return subprocess.run([binary, "-o", directory / (name + ".olean"), name + ".lean"],
                          cwd=staged, env=env, capture_output=True, text=True, timeout=_timeout())


def _build(lean, key, inputs, sources, directory, formal=FORMAL):
    """Compile every module from a staged copy of exactly the hashed sources into `directory`."""
    _, _, binary = toolchain(lean, formal)
    staged, scratch = directory / "sources", directory / ".tmp"
    staged.mkdir(mode=0o700)
    scratch.mkdir(mode=0o700)
    for module in inputs["modules"]:
        data = sources[module["name"]]
        if _sha_bytes(data) != module["source_sha256"]:
            raise ModelIdentityError("model source changed while it was identified")
        (staged / (module["name"] + ".lean")).write_bytes(data)
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(directory), "TMPDIR": str(scratch)}
    timings = {}
    for module in inputs["modules"]:
        start, name = time.monotonic(), module["name"]
        try:
            run = _compile(binary, staged, directory, name, env)
        except subprocess.TimeoutExpired as error:
            raise ModelIdentityError(f"compiling {name} exceeded {_timeout()} s") from error
        if run.returncode or not (directory / (name + ".olean")).is_file():
            raise ModelIdentityError(f"compiling {name} failed: " + (run.stdout + run.stderr)[-2000:])
        timings[name] = round(time.monotonic() - start, 3)
    shutil.rmtree(scratch)
    artifacts = {}
    for name in sorted(p.name for p in directory.glob("*.olean")):
        with _opened(directory / name, FILE_FLAGS) as fd:
            artifacts[name] = _hash_fd(fd)
    provenance = {"key": key, "inputs": inputs, "artifacts": artifacts,
                  "compile_seconds": timings, "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                  "note": "built_at and compile_seconds are informational and not part of the identity"}
    (directory / "provenance.json").write_bytes(json.dumps(provenance, indent=2, sort_keys=True).encode() + b"\n")
    for path in [*directory.rglob("*")]:
        if path.is_file():
            path.chmod(0o444)
            _fsync(path)
    _fsync(staged)
    staged.chmod(0o555)
    _fsync(directory)
    return provenance


def _discard(path):
    if os.path.islink(path):
        raise ModelIdentityError(f"refusing to remove through the symlink {path}")
    for p in [path, *path.rglob("*")]:
        if p.is_dir() and not p.is_symlink():
            p.chmod(0o700)
    shutil.rmtree(path)


def _log_build(root_fd, record):
    fd = _open_or_create(".builds.log", root_fd, os.O_WRONLY | os.O_APPEND)
    try:
        _check_fd(fd, directory=False, what=".builds.log")
        os.write(fd, _canonical(record) + b"\n")
        os.fsync(fd)
    finally:
        os.close(fd)


RESIDUE_SECONDS = 24 * 3600
RENAME_SWAP = RENAME_EXCHANGE = 0x2   # macOS renameatx_np / Linux renameat2


def _platform_exchange():
    """The platform's atomic directory exchange, or None when it has none."""
    if sys.platform == "darwin":
        fn = getattr(_libc, "renameatx_np", None)
    elif sys.platform.startswith("linux"):
        fn = getattr(_libc, "renameat2", None)
    else:
        fn = None
    if fn is None:
        return None
    fn.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
    fn.restype = ctypes.c_int
    return lambda dir_a, name_a, dir_b, name_b: fn(dir_a, os.fsencode(name_a), dir_b, os.fsencode(name_b), RENAME_EXCHANGE)


_exchange_call = _platform_exchange()


def _swap(dir_a, name_a, dir_b, name_b):
    """Atomically exchange two directory entries relative to open directories.

    There is no non-atomic fallback: if the exchange is unavailable or fails
    (for example a filesystem without RENAME_EXCHANGE), the rebuild is refused.
    """
    if _exchange_call is None:
        raise ModelIdentityError("atomic directory exchange is unavailable on this platform; rebuild refused, "
                                 "the published entry is kept")
    ctypes.set_errno(0)
    if _exchange_call(dir_a, name_a, dir_b, name_b) != 0:
        raise ModelIdentityError(f"atomic directory exchange failed ({os.strerror(ctypes.get_errno())}); "
                                 "rebuild refused, the published entry is kept")


def _actual_digests(efd, artifacts):
    digests = {}
    for name in artifacts:
        with _opened(name, FILE_FLAGS, efd, name) as fd:
            _check_fd(fd, directory=False, what=name)
            digests[name] = _hash_fd(fd)
    return digests


def _sweep(locks, real):
    """Remove residue of any key whose builder is not running, once it is old enough."""
    now = time.time()
    for area in (real / ".staging", real / ".trash"):
        for leftover in list(area.iterdir()):
            key = leftover.name.split(".")[0]
            try:
                if now - os.lstat(leftover).st_mtime < RESIDUE_SECONDS:
                    continue
                fd = _open_or_create(key + ".build", locks, os.O_RDWR)
            except FileNotFoundError:
                continue
            try:
                _check_fd(fd, directory=False, what="lock " + key + ".build")
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                if os.path.lexists(leftover):
                    _discard(leftover)
            except (BlockingIOError, FileNotFoundError):
                pass
            finally:
                os.close(fd)


def _publish(lean, key, inputs, sources, real, root_fd, formal, rebuild):
    locks = _private_dir(root_fd, ".locks")
    staging_fd = _private_dir(root_fd, ".staging")
    trash_fd = _private_dir(root_fd, ".trash")
    staging = real / ".staging"
    entry = real / key
    try:
        with _flock(locks, key + ".build", fcntl.LOCK_EX):
            # No other builder of this key is running: its residue is abandoned.
            for leftover in [*staging.glob(key + ".*"), *(real / ".trash").glob(key + ".*")]:
                _discard(leftover)
            if not rebuild and os.path.lexists(entry):
                return
            work = Path(tempfile.mkdtemp(prefix=key + ".", dir=staging))
            start, replaced_damaged = time.monotonic(), False
            try:
                provenance = _build(lean, key, inputs, sources, work, formal)
                with _flock(locks, key + ".lock", fcntl.LOCK_EX):
                    if os.path.lexists(entry) and not stat.S_ISDIR(os.lstat(entry).st_mode):
                        raise ModelIdentityError(f"model entry {key[:12]}… is not a directory; "
                                                 "remove it before rebuilding")
                    if os.path.lexists(entry):
                        try:
                            with _opened(key, DIR_FLAGS, root_fd) as efd:
                                existing, artifacts = _entry_contents(efd, key, inputs)
                                actual = _actual_digests(efd, artifacts)
                            damaged = actual != existing["artifacts"]
                        except ModelIdentityError:
                            damaged = True
                        if not damaged and actual != provenance["artifacts"]:
                            raise ModelIdentityError("rebuild did not reproduce the published artifacts; "
                                                     "the published entry is kept")
                        replaced_damaged = damaged
                        work.chmod(0o755)
                        entry.chmod(0o755)  # moving a directory across parents updates its ".."
                        try:
                            _swap(staging_fd, work.name, root_fd, key)
                        except BaseException:
                            entry.chmod(0o555)
                            raise
                        entry.chmod(0o555)
                        os.fsync(root_fd)
                        _discard(work)
                    else:
                        os.rename(work, entry)
                        entry.chmod(0o555)
                        os.fsync(root_fd)
            except BaseException:
                if work.exists():
                    _discard(work)
                raise
            _log_build(root_fd, {"key": key, "roots": [m["name"] for m in inputs["modules"]],
                                 "rebuild": rebuild, "replaced_damaged_entry": replaced_damaged,
                                 "seconds": round(time.monotonic() - start, 3),
                                 "artifacts_sha256": artifact_digest(provenance["artifacts"])})
            if replaced_damaged:
                print(f"lean_model: replaced a damaged entry {key[:12]}…", file=sys.stderr)
        _sweep(locks, real)
    finally:
        for fd in (locks, staging_fd, trash_fd):
            os.close(fd)


def _acquire(key, inputs, real, root_fd, scratch):
    """Under the shared lock, validate the entry by descriptor and clone it into scratch."""
    locks = _private_dir(root_fd, ".locks")
    try:
        with _flock(locks, key + ".lock", fcntl.LOCK_SH):
            with _opened(key, DIR_FLAGS, root_fd, f"model entry {key[:12]}…") as efd:
                provenance, artifacts = _entry_contents(efd, key, inputs)
                if scratch is None:
                    digests, path = _actual_digests(efd, artifacts), real / key
                else:
                    path, digests = _materialize(efd, artifacts, scratch, "model entry")
    finally:
        os.close(locks)
    if digests != provenance["artifacts"]:
        raise ModelIdentityError(f"model entry {key[:12]}… does not match its recorded digests")
    _check_pin(key, digests)
    return Model(path, key, provenance, "shared", digests)


def shared(lean, roots=("ResourceCFG",), *, scratch=None, rebuild=False, formal=FORMAL):
    """The shared compiled model, built once. With `scratch`, Lean gets a private validated clone."""
    try:
        key, inputs, sources = identity(lean, roots, formal)
        real, root_fd = _open_root(create=True)
        try:
            if rebuild or not os.path.lexists(real / key):
                _publish(lean, key, inputs, sources, real, root_fd, formal, rebuild)
            return _acquire(key, inputs, real, root_fd, scratch)
        finally:
            os.close(root_fd)
    except OSError as error:
        raise ModelIdentityError(f"model cache failure: {error}") from error


def clean(lean, roots=("ResourceCFG",), *, scratch, formal=FORMAL):
    """Compile a private copy inside scratch without touching the shared cache."""
    try:
        key, inputs, sources = identity(lean, roots, formal)
        scratch = secure_directory(scratch, "scratch directory", private=True)
        directory = Path(tempfile.mkdtemp(prefix="lean-model.", dir=scratch))
        provenance = _build(lean, key, inputs, sources, directory, formal)
        with _opened(directory, DIR_FLAGS) as dfd:
            _entry_contents(dfd, key, inputs)
            digests = {}
            for name in provenance["artifacts"]:
                with _opened(name, FILE_FLAGS, dfd) as fd:
                    _check_fd(fd, directory=False, what=name)
                    digests[name] = _hash_fd(fd)
        if digests != provenance["artifacts"]:
            raise ModelIdentityError("clean model does not match its recorded digests")
        _check_pin(key, digests)
        return Model(directory, key, provenance, "clean", digests)
    except OSError as error:
        raise ModelIdentityError(f"model build failure: {error}") from error


def model_directory(lean, roots=("ResourceCFG",), *, scratch=None, formal=FORMAL):
    """The compiled model for these roots, honouring CRUST_LEAN_MODEL_MODE."""
    mode = os.environ.get("CRUST_LEAN_MODEL_MODE", "shared")
    if mode == "shared":
        return shared(lean, roots, scratch=scratch, formal=formal)
    if mode != "clean":
        raise ModelIdentityError("CRUST_LEAN_MODEL_MODE must be 'shared' or 'clean'")
    if scratch is None:
        raise ModelIdentityError("clean model mode requires a private scratch directory")
    return clean(lean, roots, scratch=scratch, formal=formal)


# ------------------------------------------------------------------ commands

def reproduce(lean, receipt_model, formal=FORMAL):
    """Rebuild a receipt's model from local sources in a private directory and compare.

    Meaningful only on a compatible toolchain and platform that the reader
    trusts independently of the host that produced the receipt.
    """
    if receipt_model is None:
        return {"status": "predates-model-provenance",
                "detail": "no lean_model record: accepted only for receipts from before the cache "
                          "(they record model_sha256/ownership_sha256 only)"}
    if receipt_model.get("artifacts_sha256") != artifact_digest(receipt_model.get("artifacts", {})):
        return {"status": "inconsistent", "detail": "artifacts_sha256 does not match the recorded artifacts"}
    with tempfile.TemporaryDirectory() as work:
        model = clean(lean, [m["name"] for m in receipt_model["modules"]][-1:], scratch=work, formal=formal)
        local = model.receipt()
    same = {k: local[k] == receipt_model.get(k) for k in ("key", "toolchain", "modules", "artifacts")}
    return {"status": "reproduced" if all(same.values()) else "differs", "fields": same, "local": local}


def _find_models(obj):
    """Every model record in a receipt (`lean_model`, `linked_lean_model`, ...)."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k.endswith("lean_model") and isinstance(v, dict):
                yield v
            else:
                yield from _find_models(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from _find_models(v)


# Original L0 v1 has no detached receipt signature or top-level version.
# The version is in the graph header. Bind the entire parsed receipt, including
# its model, to the reviewed canonical JSON digests from f7e30c45. A new
# receipt needs an independently supplied pin. Never take a pin from the input.
_L0_V1_RECEIPTS = frozenset({
    "07e5a1586ef236f10b112ed0fd3220e3cbde33226f5e107690c9d8a562bb26e1",
    "e552ece1e88575e8487bba643b0a7d9601f8c637409dc932ef090fe1a52012bb",
    "44a434c779795ca7e4bfa0cf2e34023e7c7f87fb427f2a45868859b8acc638ec",
})


def _l0_candidate(obj):
    return isinstance(obj, dict) and (
        "model" in obj or str(obj.get("status", "")).startswith("l0_")
        or str(obj.get("graph", "")).startswith("l0 ")
        or str(obj.get("theorem", "")).startswith("CRust.ResourceCFG.L0.")
        or obj.get("format") == FORMAT or {"artifacts", "modules", "key"} <= obj.keys())


def _l0_v1_model(r, expected):
    def digest(v):
        return isinstance(v, str) and re.fullmatch("[0-9a-f]{64}", v) is not None

    fixed = {"status": "l0_reference_verified", "theorem": "CRust.ResourceCFG.L0.sound",
             "requires": "need <= SIZE_MAX / 2", "ensures": "result >= need and every doubling is free of wrap",
             "evidence_class": "finite normal return partial correctness, no termination claim",
             "graph_sha256": "c487af5660b69f19fc459cc21f1db4e4c1e2332c641d53f95c74bd8cd6079f72",
             "contracts_sha256": "55faec4f53f6f083c6989878678b68c69c21a3ffce906f02531fdb1171cfa895"}
    if (not isinstance(r, dict) or set(r) != fixed.keys() | {
            "function", "graph", "dependencies", "source_sha256", "production_analysis_tokens_sha256", "model"}
            or any(r[k] != v for k, v in fixed.items())):
        raise ValueError("invalid L0 v1 receipt or missing provenance")
    deps = r["dependencies"]
    if (not isinstance(r["graph"], str) or not r["graph"].startswith("l0 1 ")
            or _sha_bytes(r["graph"].encode()) != r["graph_sha256"]
            or not isinstance(r["function"], str) or not re.fullmatch("[a-zA-Z_]\\w*", r["function"], re.ASCII)
            or not digest(r["production_analysis_tokens_sha256"]) or not isinstance(deps, dict)
            or not all(k.startswith("/") and digest(v) for k, v in deps.items())
            or r["source_sha256"] not in deps.values()):
        raise ValueError("inconsistent L0 source or graph identity")
    m = r["model"]
    if (not isinstance(m, dict) or set(m) != {"key", "mode", "format", "toolchain", "modules",
                                             "artifacts", "artifacts_sha256"}
            or m["format"] != FORMAT or m["mode"] not in ("shared", "clean") or not digest(m["key"])
            or not isinstance(m["toolchain"], dict) or not isinstance(m["modules"], list)
            or not m["modules"] or not all(isinstance(x, dict) and isinstance(x.get("name"), str)
                                          and digest(x.get("source_sha256")) for x in m["modules"])
            or m["modules"][-1]["name"] != "L0Accept" or not isinstance(m["artifacts"], dict)
            or set(m["artifacts"]) != {x["name"] + ".olean" for x in m["modules"]}
            or not all(digest(v) for v in m["artifacts"].values())
            or m["artifacts_sha256"] != artifact_digest(m["artifacts"])):
        raise ValueError("invalid L0 model provenance")
    pin = _sha_bytes(_canonical(r))
    if (pin not in _L0_V1_RECEIPTS if expected is None else pin != expected):
        raise ValueError("L0 receipt and provenance do not match an independent receipt pin")
    return m


def reproduce_receipt(lean, receipt, formal=FORMAL, *, l0_pin=None):
    if l0_pin is not None or _l0_candidate(receipt):
        try:
            model = _l0_v1_model(receipt, l0_pin)
        except ValueError as error:
            return [{"status": "inconsistent", "detail": str(error)}]
        return [reproduce(lean, model, formal)]
    found = {}
    for model in _find_models(receipt):
        found.setdefault(_sha_bytes(_canonical(model)), model)
    if not found:
        return [reproduce(lean, None, formal)]
    return [reproduce(lean, m, formal) for m in found.values()]


def _release_parent():
    parent = os.environ.get("CRUST_LEAN_RELEASE_PARENT") or os.environ.get("TMPDIR")
    if not parent:
        raise ModelIdentityError("set CRUST_LEAN_RELEASE_PARENT (or TMPDIR) to a directory owned by the verifier")
    return secure_directory(parent, "release parent")


def release(lean, roots, command, record, keep=False, formal=FORMAL):
    """Run `command` against a fresh private cache built once, pinned, and verified afterwards.

    Returns the command's status, or 70 when the setup or the post-run
    verification fails. A record is always written.
    """
    saved = {k: os.environ.get(k) for k in ("CRUST_LEAN_MODEL_CACHE", "CRUST_LEAN_MODEL_MODE", "CRUST_LEAN_MODEL_PIN",
                                            "CRUST_LEAN_REFERENCE_DIR", "CRUST_LEAN_REFERENCE_PIN")}
    result, run = {"returncode": None, "post_run_verification": None}, None
    try:
        run = Path(tempfile.mkdtemp(prefix="crust-release.", dir=_release_parent()))
        os.environ["CRUST_LEAN_MODEL_CACHE"] = str(run / "cache")
        os.environ.pop("CRUST_LEAN_MODEL_MODE", None)
        os.environ.pop("CRUST_LEAN_MODEL_PIN", None)
        start = time.monotonic()
        models = {root: shared(lean, (root,), scratch=run, formal=formal) for root in roots}
        result["model_build_seconds"] = round(time.monotonic() - start, 3)
        pin = ",".join(f"{m.key}:{artifact_digest(m.digests)}" for m in models.values())
        os.environ["CRUST_LEAN_MODEL_PIN"] = pin
        # The compiled reference (lean_reference): the ResourceCFG model compiled to native code once for the run,
        # pinned by its identity digest and verified again after the run, like the model artifacts.
        reference = None
        if "ResourceCFG" in models:
            from lean_reference import build as build_reference, verify as verify_reference
            start = time.monotonic()
            build_reference(lean, models["ResourceCFG"], run / "reference", formal)
            reference = verify_reference(run / "reference", models["ResourceCFG"])
            result["reference_build_seconds"] = round(time.monotonic() - start, 3)
            os.environ["CRUST_LEAN_REFERENCE_DIR"] = str(run / "reference")
            os.environ["CRUST_LEAN_REFERENCE_PIN"] = reference.digest
            result["reference"] = {"identity_sha256": reference.digest, "identity": reference.document,
                                   "build_times": json.loads((run / "reference/build-times.json").read_text())}
        env = dict(os.environ, **{f"CRUST_LEAN_MODEL_PATH_{root.upper()}": str(m.path) for root, m in models.items()})
        result.update(pin=pin, models={root: m.receipt() for root, m in models.items()})
        start = time.monotonic()
        result["returncode"] = subprocess.run(command, env=env).returncode
        result["command_seconds"] = round(time.monotonic() - start, 3)
        failures = []
        for root, m in models.items():
            try:
                again = shared(lean, (root,), scratch=run, formal=formal)
                with _opened(m.path, DIR_FLAGS) as pfd:
                    used = _actual_digests(pfd, m.digests)
                if again.digests != m.digests or used != m.digests:
                    failures.append(f"{root}: artifacts changed during the run")
            except (ModelIdentityError, OSError) as error:
                failures.append(f"{root}: {error}")
        if reference is not None:
            try:
                verify_reference(run / "reference", models["ResourceCFG"], reference.digest)
            except Exception as error:  # noqa: BLE001 - any failure invalidates the run
                failures.append(f"compiled reference: {error}")
        result["post_run_verification"] = failures or "passed"
        log = run / "cache/.builds.log"
        builds = []
        for line in log.read_text().splitlines():
            try:
                builds.append(json.loads(line))
            except ValueError:
                builds.append({"unparsed": line})
        result["builds"] = builds
    except (ModelIdentityError, OSError) as error:
        result["post_run_verification"] = [f"release failed: {error}"]
    finally:
        try:
            Path(record).write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        finally:
            try:
                if run is not None and not keep and run.exists():
                    _discard(run)
            finally:
                for k, v in saved.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v
    if result["post_run_verification"] != "passed":
        return 70
    return result["returncode"]


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--lean", required=True, type=Path)
    cli.add_argument("--module", action="append", help="root module (default ResourceCFG)")
    cli.add_argument("--formal", type=Path, default=FORMAL, help="model source directory")
    sub = cli.add_subparsers(dest="command")
    sub.add_parser("path", help="build if needed and print the shared entry path (not for checks)")
    sub.add_parser("key", help="print the identity without compiling")
    sub.add_parser("provenance", help="print the shared entry's provenance")
    sub.add_parser("pin", help="print the CRUST_LEAN_MODEL_PIN value for the shared entry")
    sub.add_parser("rebuild", help="recompile; replace a valid entry only if byte-identical")
    rep = sub.add_parser("reproduce", help="rebuild a receipt's model privately and compare")
    rep.add_argument("receipt", type=Path)
    rep.add_argument("--l0-pin", help="independently trusted SHA-256 of canonical L0 v1 receipt JSON")
    rel = sub.add_parser("release", help="run a command against a fresh, pinned, private cache")
    rel.add_argument("--record", required=True, type=Path)
    rel.add_argument("--keep", action="store_true")
    rel.add_argument("cmd", nargs=argparse.REMAINDER)
    args = cli.parse_args()
    roots = tuple(args.module or ("ResourceCFG",))
    if args.command == "key":
        key, inputs, _ = identity(args.lean, roots, args.formal)
        print(json.dumps({"key": key, "inputs": inputs}, indent=2, sort_keys=True))
    elif args.command == "reproduce":
        def unique(pairs):
            obj = dict(pairs)
            if len(obj) != len(pairs):
                raise ValueError("duplicate receipt key")
            return obj
        try:
            receipt = json.loads(args.receipt.read_text(), object_pairs_hook=unique)
        except ValueError as error:
            cli.error(str(error))
        results = reproduce_receipt(args.lean, receipt, args.formal, l0_pin=args.l0_pin)
        print(json.dumps(results, indent=2, sort_keys=True))
        sys.exit(0 if all(r["status"] in ("reproduced", "predates-model-provenance") for r in results) else 1)
    elif args.command == "release":
        cmd = args.cmd[1:] if args.cmd[:1] == ["--"] else args.cmd
        if not cmd:
            cli.error("release needs a command after --")
        sys.exit(release(args.lean, roots, cmd, args.record, args.keep, args.formal))
    else:
        model = shared(args.lean, roots, rebuild=args.command == "rebuild", formal=args.formal)
        if args.command == "provenance":
            print(json.dumps(model.provenance, indent=2, sort_keys=True))
        elif args.command == "pin":
            print(f"{model.key}:{artifact_digest(model.digests)}")
        else:
            print(model.path)


if __name__ == "__main__":
    try:
        main()
    except ModelIdentityError as error:
        sys.exit(f"lean_model: {error}")
