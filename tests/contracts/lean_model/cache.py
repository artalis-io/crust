"""Adversarial qualification of the shared compiled-model cache.

Runs the production cache code with the real Lean toolchain on a small
two-module model, in a private working directory, so every case is fast and
isolated. Covers identity and invalidation, filesystem policy (permissions,
ownership, symlinks, hard links, unexpected files), artifact and record
substitution with and without pinning, stale identities, changed toolchains,
failed, interrupted and concurrent builds, concurrent readers during rebuilds,
non-reproducible rebuilds, timeouts, clean mode, receipt provenance and
historical receipt compatibility, and isolated release runs.
"""
import argparse
import ctypes
import errno
import fcntl
import json
import os
from pathlib import Path
import shutil
import stat
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "src/contracts"))
import lean_model as lm  # noqa: E402
from lean_model import ModelIdentityError  # noqa: E402

DARWIN = sys.platform == "darwin"
LIB = ".dylib" if DARWIN else ".so"
if not DARWIN and not shutil.which("setfacl"):
    raise SystemExit("FAILED: setfacl (the acl package) is required to test Linux ACL handling")


# On Linux a write-granting named ACL entry raises the ACL mask, which is reflected in the
# group mode bits, so the mode test refuses it first. The case the ACL test alone decides
# (a named read-only entry) is checked separately.
GRANT_REFUSAL = "ACL" if DARWIN else "writable"


def tree_state(root):
    """Every entry of a tree by relative path: its mode, owner, size, and (for a file) its device and
    inode. Used to show that the installed toolchain is never changed, and that a disposable copy
    shares no file with it."""
    state = {}
    for base, dirs, files in os.walk(root):
        for name in dirs + files:
            path = Path(base, name)
            st = path.lstat()
            state[str(path.relative_to(root))] = (st.st_mode, st.st_uid, st.st_size, st.st_dev, st.st_ino)
    return state


def copy_tree(src, dst):
    """A private, disposable copy of a toolchain, which may be installed read-only: a full byte copy
    (no clone, no hard link), with only the copy made owner-writable. It shares no file with the
    original."""
    subprocess.run(["cp", "-R", src, dst] if DARWIN else ["cp", "-r", "--no-preserve=links", src, dst], check=True)
    # Only the copy becomes writable, by its owner alone, whatever the umask. (chmod -R does not
    # follow symbolic links; their own mode bits carry no meaning on Linux.)
    subprocess.run(["chmod", "-R", "u+w,go-w", dst], check=True)


def grant_acl(path, default=False):
    """Give another principal write access through an extended ACL."""
    if DARWIN:
        subprocess.run(["chmod", "+a", "everyone allow write,add_file,delete_child", path], check=True)
    else:
        subprocess.run(["setfacl", *(["-d"] if default else []), "-m", "u:nobody:rwx", path], check=True)


def clear_acl(*paths):
    subprocess.run(["chmod", "-N", *paths] if DARWIN else ["setfacl", "-b", *paths], check=True)


def fd_path(fd):
    """Test-only: the pathname behind a descriptor, used to scope a simulation, never as identity evidence."""
    if DARWIN:
        return fcntl.fcntl(fd, 50, bytes(1024)).rstrip(b"\0").decode()  # F_GETPATH
    return os.readlink(f"/proc/self/fd/{fd}")


# Fixtures are built with a fixed umask so their permissions do not depend on the host
# (Ubuntu user accounts default to 002, which would make every created directory group-writable).
os.umask(0o022)

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--lean", required=True, type=Path)
args = cli.parse_args()
LEAN = args.lean.resolve()
checks = []


def check(label, ok):
    checks.append(label)
    if not ok:
        raise SystemExit("FAILED: " + label)


def refused(label, action, needle=""):
    try:
        action()
    except ModelIdentityError as error:
        if needle not in str(error):
            raise SystemExit(f"FAILED: {label}: unexpected refusal: {error}")
        checks.append(label)
        return
    raise SystemExit(f"FAILED: {label} (was accepted)")


BASE = "def base : Nat := 41\n"
TOP = "import Base\n\ndef main : IO Unit := IO.println (base + 1)\n"


def write_model(folder, base=BASE, top=TOP):
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Base.lean").write_text("-- a comment before imports\n" + base)
    (folder / "Top.lean").write_text(top)
    (folder / "Unrelated.lean").write_text("def unrelated := 0\n")
    return folder


def run_top(model, scratch):
    runner = Path(scratch) / "Run.lean"
    runner.write_text("import Top\n")
    out = subprocess.run([LEAN, "--run", runner], env={"PATH": "/usr/bin:/bin", "LEAN_PATH": str(model.path)},
                         capture_output=True, text=True, timeout=120)
    return out.stdout.strip()


def scratch_dir():
    return Path(tempfile.mkdtemp(dir=WORK / "scratch"))


def builds(cache):
    log = cache / ".builds.log"
    return [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []


def loosen(path):
    for p in [path, *path.rglob("*")]:
        if not p.is_symlink():
            p.chmod(0o700 if p.is_dir() else 0o600)


def seal(entry):
    for p in entry.rglob("*"):
        if p.is_file():
            p.chmod(0o444)
    (entry / "sources").chmod(0o555)
    entry.chmod(0o555)


def use(cache, formal, **kw):
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(cache)
    return lm.shared(LEAN, ("Top",), scratch=scratch_dir(), formal=formal, **kw)


def child(code, cache):
    """Run cache code in a separate process (concurrency and crash cases)."""
    env = dict(os.environ, CRUST_LEAN_MODEL_CACHE=str(cache))
    prelude = (f"import sys, pathlib, os; sys.path.insert(0, {str(ROOT / 'src/contracts')!r}); "
               "import lean_model as lm\n")
    return subprocess.Popen([sys.executable, "-c", prelude + code], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True)


HISTORICAL = {str(p): lm._sha_bytes(p.read_bytes())
              for p in sorted({*(ROOT / "tests/contracts").glob("*/receipts/**/*.json"),
                               *(ROOT / "tests/contracts").glob("*/r?-qualification.json")})}

with tempfile.TemporaryDirectory() as work:
    WORK = Path(work).resolve()
    (WORK / "scratch").mkdir(mode=0o700)
    formal = write_model(WORK / "formal")
    for var in ("CRUST_LEAN_MODEL_MODE", "CRUST_LEAN_MODEL_PIN", "CRUST_LEAN_MODEL_COMPILE_TIMEOUT"):
        os.environ.pop(var, None)

    # --- Identity and invalidation.
    key, inputs, _ = lm.identity(LEAN, ("Top",), formal)
    check("closure lists dependencies first", [m["name"] for m in inputs["modules"]] == ["Base", "Top"])
    os.utime(formal / "Base.lean", (1, 1))
    (formal / "Unrelated.lean").write_text("def unrelated := 1\n")
    check("timestamps and unrelated files do not change identity", lm.identity(LEAN, ("Top",), formal)[0] == key)
    check("identity is independent of the source location",
          lm.identity(LEAN, ("Top",), write_model(WORK / "elsewhere"))[0] == key)
    changed = write_model(WORK / "changed", base="def base : Nat := 99\n")
    check("a dependency change invalidates the root", lm.identity(LEAN, ("Top",), changed)[0] != key)
    check("a root change invalidates the root",
          lm.identity(LEAN, ("Top",), write_model(WORK / "root", top=TOP.replace("+ 1", "+ 2")))[0] != key)
    spaced = write_model(WORK / "spaced", top="  /- indented\n  comment -/\nimport\n  Base -- note\n"
                         + TOP.split("\n", 1)[1])
    check("indented comments and continued imports are parsed",
          lm.identity(LEAN, ("Top",), spaced)[1]["modules"][1]["imports"] == ["Base"])
    refused("an unresolvable import is refused",
            lambda: lm.identity(LEAN, ("Top",), write_model(WORK / "missing", top="import Absent\n")),
            "cannot resolve import")
    refused("cyclic imports are refused",
            lambda: lm.identity(LEAN, ("Top",), write_model(WORK / "cyclic", base="import Top\n")), "cyclic")
    refused("an unidentifiable toolchain is refused", lambda: lm.identity(WORK / "no-lean", ("Top",), formal),
            "toolchain")

    # Only the toolchain binary itself may run: the binary identified is the binary invoked.
    wrapper = WORK / "bin/lean"
    wrapper.parent.mkdir()
    wrapper.write_text(f'#!/bin/sh\nexec "{LEAN}" "$@"\n')
    wrapper.chmod(0o755)
    refused("a wrapper around the toolchain binary is refused", lambda: lm.identity(wrapper, ("Top",), formal),
            "wrappers")
    (WORK / "bin/link").symlink_to(LEAN)
    check("a symlink to the toolchain binary is the toolchain binary",
          lm.identity(WORK / "bin/link", ("Top",), formal)[0] == key)
    exposed = WORK / "exposed"
    exposed.mkdir()
    exposed.chmod(0o777)
    marker = WORK / "ran"
    (exposed / "lean").write_text(f'#!/bin/sh\ntouch "{marker}"\nexec "{LEAN}" "$@"\n')
    (exposed / "lean").chmod(0o777)
    refused("an executable in a directory others can write is refused before it runs",
            lambda: lm.identity(exposed / "lean", ("Top",), formal), "writable")
    check("the refused executable never ran", not marker.exists())
    (exposed / "lean").unlink()
    (exposed / "lean").symlink_to(LEAN)
    refused("after a good identification, a symlink in a directory others can write is still refused",
            lambda: lm.identity(exposed / "lean", ("Top",), formal), "writable")
    (exposed / "lean").unlink()
    (exposed / "hop").symlink_to(LEAN)
    (WORK / "bin/chain").symlink_to(exposed / "hop")
    refused("a symlink chain with a hop in a directory others can write is refused",
            lambda: lm.identity(WORK / "bin/chain", ("Top",), formal), "writable")
    refused("an executable path containing '..' is refused",
            lambda: lm.identity(WORK / "bin/../bin/link", ("Top",), formal), "'..'")
    os.environ["DYLD_INSERT_LIBRARIES"] = "/nonexistent.dylib"
    refused("a loader-redirecting environment is refused", lambda: lm.identity(LEAN, ("Top",), formal),
            "DYLD_INSERT_LIBRARIES")
    os.environ.pop("DYLD_INSERT_LIBRARIES")

    # A changed toolchain (a private copy with one library file altered) is a different identity.
    prefix = Path(subprocess.check_output([LEAN, "--print-prefix"], text=True).strip()).resolve()
    installed_before = tree_state(prefix)
    toolchain = WORK / "toolchain"
    copy_tree(prefix, toolchain)
    copied = tree_state(toolchain)
    original_files = {(v[3], v[4]) for v in installed_before.values() if stat.S_ISREG(v[0])}
    check("the disposable toolchain copy has every entry of the installed toolchain and shares no file with it",
          set(copied) == set(installed_before) and
          not any(stat.S_ISREG(v[0]) and (v[3], v[4]) in original_files for v in copied.values()))
    check("only the copy is writable: no file or directory of the copy is group- or other-writable",
          not any(v[0] & (stat.S_IWGRP | stat.S_IWOTH) for v in copied.values() if not stat.S_ISLNK(v[0])))
    lm._toolchains.clear()
    check("the disposable copy has the installed toolchain's identity before any change",
          lm.identity(toolchain / "bin/lean", ("Top",), formal)[1]["toolchain"]["library_sha256"]
          == inputs["toolchain"]["library_sha256"])
    lm._toolchains.clear()  # the next identity is computed afresh, as each control below does
    lake = next((toolchain / "lib/lean/Lake").rglob("*.olean"))
    lake.chmod(0o644)
    with open(lake, "ab") as f:
        f.write(b"\0")
    altered = lm.identity(toolchain / "bin/lean", ("Top",), formal)
    check("a changed toolchain library changes the identity",
          altered[0] != key and altered[1]["toolchain"]["library_sha256"] != inputs["toolchain"]["library_sha256"])
    lake.write_bytes(lake.read_bytes()[:-1])
    lm._toolchains.clear()
    check("the restored toolchain clone has the original identity",
          lm.identity(toolchain / "bin/lean", ("Top",), formal)[1]["toolchain"]["library_sha256"]
          == inputs["toolchain"]["library_sha256"])
    acl_target = toolchain / ("lib/lean/libInit_shared" + LIB)
    grant_acl(acl_target)
    lm._toolchains.clear()
    refused("a toolchain file with an access-granting ACL is refused",
            lambda: lm.identity(toolchain / "bin/lean", ("Top",), formal), "writable")
    clear_acl(acl_target)
    shutil.copy(toolchain / ("lib/lean/libleanshared" + LIB), toolchain / ("lib/libleanshared" + LIB))
    lm._toolchains.clear()
    check("a library placed earlier on the binary's rpath changes the identity",
          lm.identity(toolchain / "bin/lean", ("Top",), formal)[0] != altered[0] and
          lm._toolchains[toolchain.resolve()][0]["library_sha256"] != inputs["toolchain"]["library_sha256"])
    lm._toolchains.clear()
    check("the installed toolchain is unchanged: every entry's mode, owner, size and file, and its identity",
          tree_state(prefix) == installed_before and
          lm.identity(LEAN, ("Top",), formal)[1]["toolchain"]["library_sha256"] == inputs["toolchain"]["library_sha256"])
    shutil.rmtree(toolchain)
    check("the disposable toolchain copy is removed", not toolchain.exists())

    # --- Publication, private clones and reuse.
    cache = WORK / "cache"
    compiled_with = []
    original_compile = lm._compile
    lm._compile = lambda binary, *rest: (compiled_with.append(binary), original_compile(binary, *rest))[1]
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(cache)
    model = lm.shared(LEAN, ("Top",), scratch=scratch_dir(), formal=formal)
    lm._compile = original_compile
    check("compilation uses the identified toolchain binary", compiled_with == [prefix / "bin/lean"] * 2)
    check("the cache root is private", (cache.stat().st_mode & 0o777) == 0o700)
    fresh = WORK / "umask002/a/b/cache"
    job = subprocess.run([sys.executable, "-c",
                          "import os, sys, pathlib, tempfile; os.umask(0o002); "
                          f"sys.path.insert(0, {str(ROOT / 'src/contracts')!r}); import lean_model as lm; "
                          f"os.environ['CRUST_LEAN_MODEL_CACHE'] = {str(fresh)!r}; "
                          f"lm.shared({str(LEAN)!r}, ('Top',), formal=pathlib.Path({str(formal)!r}))"],
                         capture_output=True, text=True)
    check("first use under umask 002 succeeds with private intermediate directories",
          job.returncode == 0 and all((d.stat().st_mode & 0o077) == 0
                                      for d in (WORK / "umask002", WORK / "umask002/a", WORK / "umask002/a/b", fresh)))
    check("Lean receives a private clone inside the scratch directory", (WORK / "scratch") in model.path.parents)
    check("the clone's digests are the recorded digests", model.digests == model.provenance["artifacts"])
    check("the compiled model runs", run_top(model, WORK) == "42")
    again = use(cache, write_model(WORK / "moved"))
    check("an identical model elsewhere reuses the entry", len(builds(cache)) == 1 and again.key == key)
    other = use(cache, changed)
    check("a changed model gets its own entry", other.key != key and run_top(other, WORK) == "100")
    entry = cache / key

    # --- Filesystem policy.
    cache.chmod(0o770)
    refused("a group-writable cache root is refused", lambda: use(cache, formal), "writable")
    cache.chmod(0o750)
    refused("a cache root readable by others is refused", lambda: use(cache, formal), "not private")
    cache.chmod(0o700)
    entry.chmod(0o757)
    refused("a writable entry is refused", lambda: use(cache, formal), "writable")
    entry.chmod(0o555)
    real_uid = lm._uid
    lm._uid = lambda: os.geteuid() + 1
    refused("a cache path owned by another user is refused", lambda: use(cache, formal), "not owned")
    lm._uid = real_uid
    # Descriptor-level ownership: make only the entry's artifact appear foreign.
    real_fstat = os.fstat

    def foreign_fstat(fd):
        st = real_fstat(fd)
        where = fd_path(fd)
        if where.startswith(str(entry) + "/") and where.endswith(".olean"):
            return os.stat_result((st.st_mode, st.st_ino, st.st_dev, st.st_nlink, st.st_uid + 1, *st[5:10]))
        return st
    os.fstat = foreign_fstat
    refused("an artifact owned by another user is refused at the descriptor", lambda: use(cache, formal),
            "not owned")
    os.fstat = real_fstat
    acl_dir = scratch_dir()
    grant_acl(acl_dir)
    refused("a scratch directory with an access-granting ACL is refused",
            lambda: lm.shared(LEAN, ("Top",), scratch=acl_dir, formal=formal), GRANT_REFUSAL)
    clear_acl(acl_dir)
    if DARWIN:
        deny_dir = scratch_dir()
        subprocess.run(["chmod", "+a", "everyone deny delete", deny_dir], check=True)
        check("a deny-only ACL is accepted", lm.shared(LEAN, ("Top",), scratch=deny_dir, formal=formal).key == key)
        clear_acl(deny_dir)
    else:
        # Linux: the four ACL states are distinguished; only an absent ACL is accepted.
        base_dir = scratch_dir()
        subprocess.run(["setfacl", "-m", "u::rwx,g::---,o::---", base_dir], check=True)
        # ext4 stores no attribute for an ACL equivalent to the mode bits, so this is the absent state.
        check("a minimal (base-entry) POSIX ACL is accepted as absent",
              lm.linux_acl_state(path=base_dir)[0] == "absent" and
              lm.shared(LEAN, ("Top",), scratch=base_dir, formal=formal).key == key)
        read_dir = scratch_dir()
        subprocess.run(["setfacl", "-m", "u:nobody:r-x", read_dir], check=True)
        check("a named read-only POSIX ACL entry is classified extended", lm.linux_acl_state(path=read_dir)[0] == "extended")
        refused("an extended POSIX ACL is refused even without write", lambda: lm.shared(
            LEAN, ("Top",), scratch=read_dir, formal=formal), "ACL")
        inherit_dir = scratch_dir()
        grant_acl(inherit_dir, default=True)
        check("an inheritable default ACL is classified extended", lm.linux_acl_state(path=inherit_dir)[0] == "extended")
        refused("an inheritable default ACL is refused", lambda: lm.shared(
            LEAN, ("Top",), scratch=inherit_dir, formal=formal), "ACL")
        clear_acl(read_dir, inherit_dir)
        real_listxattr, real_getxattr = os.listxattr, os.getxattr
        probe_dir = scratch_dir()

        def fake_listxattr(error=None, names=None):
            def fake(target=None, *a, **kw):
                if str(target) == str(probe_dir):
                    if error:
                        raise OSError(error, os.strerror(error))
                    return names
                return real_listxattr(target, *a, **kw)
            return fake
        for label, fake, needle in (
                ("an unreadable ACL is refused, not assumed safe", fake_listxattr(error=errno.EACCES), "ACL unreadable"),
                ("an unsupported ACL mechanism is refused, not assumed safe", fake_listxattr(error=errno.ENOTSUP),
                 "ACL unsupported"),
                ("an NFSv4 ACL is refused", fake_listxattr(names=["system.nfs4_acl"]), "ACL")):
            os.listxattr = fake
            refused(label, lambda: lm.shared(LEAN, ("Top",), scratch=probe_dir, formal=formal), needle)
            os.listxattr = real_listxattr
        os.listxattr = fake_listxattr(names=[lm.POSIX_ACL_ACCESS])
        os.getxattr = lambda target=None, *a, **kw: b"junk" if str(target) == str(probe_dir) else real_getxattr(target, *a, **kw)
        refused("a malformed POSIX ACL is refused as unreadable",
                lambda: lm.shared(LEAN, ("Top",), scratch=probe_dir, formal=formal), "malformed")
        os.listxattr, os.getxattr = real_listxattr, real_getxattr
    loose_parent = WORK / "loose-parent"
    loose_parent.mkdir()
    loose_parent.chmod(0o755)
    (loose_parent / "dot").symlink_to(".")
    refused("a path ending in a symlink to '.' is checked as the final directory",
            lambda: lm.secure_directory(loose_parent / "dot", "t", private=True), "not private")
    open_dir = WORK / "open"
    open_dir.mkdir()
    open_dir.chmod(0o777)
    (open_dir / "link").symlink_to(cache)
    refused("a cache root reached through a symlink others can replace is refused",
            lambda: use(open_dir / "link", formal), "writable")
    trusted = WORK / "trusted"
    trusted.mkdir(mode=0o755)
    (trusted / "link").symlink_to(cache)
    check("a symlink in a trusted directory may name the cache root", use(trusted / "link", formal).key == key)
    loose = WORK / "loose"
    loose.mkdir()
    loose.chmod(0o755)
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(cache)
    refused("a scratch directory others can read is refused",
            lambda: lm.shared(LEAN, ("Top",), scratch=loose, formal=formal), "not private")

    copy = WORK / "entry-copy"
    shutil.copytree(entry, copy, symlinks=True)
    loosen(entry)
    os.rename(entry, WORK / "entry-real")
    os.symlink(copy, entry)
    refused("an entry replaced by a symlink is refused", lambda: use(cache, formal), "symlink")
    os.unlink(entry)
    os.rename(WORK / "entry-real", entry)
    artifact = entry / "Base.olean"
    saved = artifact.read_bytes()
    artifact.unlink()
    artifact.symlink_to(copy / "Base.olean")
    refused("an artifact replaced by a symlink is refused", lambda: use(cache, formal), "symlink")
    artifact.unlink()
    artifact.write_bytes(saved)
    os.link(artifact, WORK / "alias.olean")
    refused("an artifact with another hard link is refused", lambda: use(cache, formal), "hard link")
    (WORK / "alias.olean").unlink()
    (entry / "Stray.olean").write_bytes(b"")
    refused("an unexpected file in an entry is refused", lambda: use(cache, formal), "unexpected")
    (entry / "Stray.olean").unlink()
    (entry / "Std").mkdir()
    refused("an unexpected package directory in an entry is refused", lambda: use(cache, formal), "unexpected")
    (entry / "Std").rmdir()
    (entry / "sources/Extra.lean").write_text("")
    refused("an unexpected source file is refused", lambda: use(cache, formal), "unexpected source")
    (entry / "sources/Extra.lean").unlink()
    grant_acl(artifact)
    refused("an artifact with an access-granting ACL is refused", lambda: use(cache, formal), GRANT_REFUSAL)
    clear_acl(artifact)
    if not DARWIN:
        # Descriptor-based ACL decisions (artifacts are checked through open descriptors).
        subprocess.run(["setfacl", "-m", "u:nobody:r--", artifact], check=True)
        refused("an artifact with a named read-only ACL entry is refused at the descriptor",
                lambda: use(cache, formal), "ACL")
        clear_acl(artifact)
        real_listxattr = os.listxattr

        def fd_fake(error=None, names=None):
            def fake(target=None, *a, **kw):
                if isinstance(target, int) and fd_path(target) == str(artifact):
                    if error:
                        raise OSError(error, os.strerror(error))
                    return names
                return real_listxattr(target, *a, **kw)
            return fake
        for label, fake, needle in (
                ("an artifact whose ACL is unreadable is refused at the descriptor", fd_fake(error=errno.EACCES), "ACL unreadable"),
                ("an artifact on a filesystem without attribute support is refused at the descriptor",
                 fd_fake(error=errno.ENOTSUP), "ACL unsupported"),
                ("an artifact with an uninterpreted access attribute is refused at the descriptor",
                 fd_fake(names=["system.cifs_acl"]), "ACL")):
            os.listxattr = fake
            refused(label, lambda: use(cache, formal), needle)
            os.listxattr = real_listxattr
        real_fs = lm._linux_filesystem
        lm._linux_filesystem = lambda fd=None, path=None: 0x6969 if fd is not None and fd_path(fd) == str(artifact) \
            else real_fs(fd=fd, path=path)
        refused("an artifact on an unqualified filesystem type (NFS) is refused", lambda: use(cache, formal),
                "not a qualified local filesystem")
        lm._linux_filesystem = real_fs
    real_clone = lm._clone
    lm._clone = lambda *a: (real_clone(*a), (0, 0))[1]
    refused("a clone that is not the file just copied is refused", lambda: use(cache, formal),
            "not the file that was copied")
    lm._clone = real_clone
    check("the restored entry validates", use(cache, formal).digests == model.digests)
    lm._fclonefileat, saved_clone = None, lm._fclonefileat
    check("the byte-copy fallback yields the same validated artifacts", use(cache, formal).digests == model.digests)
    lm._fclonefileat = saved_clone

    # --- Substitution and pinning.
    artifact.write_bytes(saved + b"\0")
    refused("a substituted artifact is refused", lambda: use(cache, formal), "recorded digests")
    record_text = (entry / "provenance.json").read_text()
    record = json.loads(record_text)
    forged = dict(record, artifacts=dict(record["artifacts"], **{"Base.olean": lm._sha_bytes(saved + b"\0")}))
    (entry / "provenance.json").write_text(json.dumps(forged))
    check("without a pin, a consistent artifact-and-record substitution is undetectable (documented limit)",
          use(cache, formal).digests["Base.olean"] == lm._sha_bytes(saved + b"\0"))
    pin = f"{key}:{lm.artifact_digest(model.digests)}"
    os.environ["CRUST_LEAN_MODEL_PIN"] = pin
    refused("with a pin, a consistent artifact-and-record substitution is refused", lambda: use(cache, formal),
            "pinned")
    artifact.write_bytes(saved)
    (entry / "provenance.json").write_text(record_text)
    check("the pinned, restored entry validates", use(cache, formal).digests == model.digests)
    os.environ["CRUST_LEAN_MODEL_PIN"] = f"{key}:{'0' * 64}"
    refused("an incorrect pinned digest is refused", lambda: use(cache, formal), "pinned")
    os.environ["CRUST_LEAN_MODEL_PIN"] = "garbage"
    refused("a malformed pin is refused", lambda: use(cache, formal), "malformed")
    os.environ["CRUST_LEAN_MODEL_PIN"] = pin
    refused("a stale model identity is refused while pinned", lambda: use(cache, changed), "not pinned")
    os.environ.pop("CRUST_LEAN_MODEL_PIN")
    different = dict(record, inputs=dict(record["inputs"], compile=dict(record["inputs"]["compile"], options=["-Dx"])))
    (entry / "provenance.json").write_text(json.dumps(different))
    refused("a record for different inputs is refused", lambda: use(cache, formal), "different inputs")
    (entry / "provenance.json").write_text(record_text)
    seal(entry)
    check("the sealed entry is valid again", use(cache, formal).digests == model.digests)

    # --- Failed, interrupted and timed-out builds.
    broken = write_model(WORK / "broken", base="def base : Nat := \n")
    refused("a failing compilation is reported", lambda: use(cache, broken), "compiling Base failed")
    check("a failed build is not published", not (cache / lm.identity(LEAN, ("Top",), broken)[0]).exists())
    check("a failed build leaves no staging residue", not any((cache / ".staging").iterdir()))

    slow = write_model(WORK / "slow", base="#eval IO.sleep 10000\ndef base : Nat := 5\n")
    slow_key = lm.identity(LEAN, ("Top",), slow)[0]
    job = child(f"lm.shared({str(LEAN)!r}, ('Top',), formal=pathlib.Path({str(slow)!r}))", cache)
    deadline = time.monotonic() + 60
    while not any((cache / ".staging").glob(slow_key + ".*/sources/Base.lean")) and time.monotonic() < deadline:
        time.sleep(0.2)
    time.sleep(1)
    job.send_signal(signal.SIGKILL)
    job.wait()
    check("a builder killed mid-compilation publishes nothing", not (cache / slow_key).exists())
    check("a killed builder leaves staging residue", any((cache / ".staging").glob(slow_key + ".*")))
    job = child("os.rename = lambda *a: os._exit(9)\n"
                f"lm.shared({str(LEAN)!r}, ('Top',), formal=pathlib.Path({str(slow)!r}))", cache)
    job.wait(timeout=600)
    check("a builder killed at publication publishes nothing",
          job.returncode == 9 and not (cache / slow_key).exists())
    os.environ["CRUST_LEAN_MODEL_COMPILE_TIMEOUT"] = "2"
    refused("a compilation over the configured timeout is refused", lambda: use(cache, slow), "exceeded 2 s")
    os.environ["CRUST_LEAN_MODEL_COMPILE_TIMEOUT"] = "soon"
    refused("an invalid timeout is refused", lambda: use(cache, slow), "positive")
    os.environ.pop("CRUST_LEAN_MODEL_COMPILE_TIMEOUT")
    check("the default compile timeout is 2400 s", lm._timeout() == 2400)
    recovered = use(cache, slow)
    check("the next build discards residue and publishes",
          recovered.key == slow_key and not any((cache / ".staging").glob(slow_key + ".*")))

    # --- Concurrent builders, readers and rebuilds.
    racers = write_model(WORK / "racers", base="def base : Nat := 7\n")
    race = WORK / "race-cache"
    jobs = [child(f"print(lm.shared({str(LEAN)!r}, ('Top',), formal=pathlib.Path({str(racers)!r})).key)", race)
            for _ in range(4)]
    outs = [j.communicate(timeout=600) for j in jobs]
    check("concurrent first builders all succeed", all(j.returncode == 0 for j in jobs))
    check("concurrent first builders share one entry", len({o.strip() for o, _ in outs}) == 1)
    check("concurrent first builders compile once", len(builds(race)) == 1)
    before = use(race, racers).digests
    reader = ("import tempfile\nseen = set()\nfor _ in range(6):\n"
              "    with tempfile.TemporaryDirectory() as s:\n"
              f"        m = lm.shared({str(LEAN)!r}, ('Top',), scratch=s, formal=pathlib.Path({str(racers)!r}))\n"
              "        seen.add(lm.artifact_digest(m.digests))\nprint(len(seen), seen.pop())")
    readers = [child(reader, race) for _ in range(4)]
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(race)
    for _ in range(2):
        lm.shared(LEAN, ("Top",), formal=racers, rebuild=True)
    outs = [r.communicate(timeout=600) for r in readers]
    check("readers concurrent with rebuilds all succeed", all(r.returncode == 0 for r in readers))
    check("readers concurrent with rebuilds see one artifact set",
          len({o.strip() for o, _ in outs}) == 1 and all(o.startswith("1 ") for o, _ in outs))
    check("rebuilds are logged", [b["rebuild"] for b in builds(race)] == [False, True, True])
    race_key = lm.identity(LEAN, ("Top",), racers)[0]
    holder = child("import fcntl, time\n"
                   f"fd = os.open({str(race / '.locks' / (race_key + '.lock'))!r}, os.O_RDWR)\n"
                   "fcntl.flock(fd, fcntl.LOCK_SH); print('held', flush=True); time.sleep(5)\n"
                   "released = time.time(); fcntl.flock(fd, fcntl.LOCK_UN); print(released, flush=True)", race)
    check("a reader holds the shared lock", holder.stdout.readline().strip() == "held")
    swap_times, real_swap = [], lm._swap
    lm._swap = lambda *a: (swap_times.append(time.time()), real_swap(*a))[1]
    lm.shared(LEAN, ("Top",), formal=racers, rebuild=True)
    lm._swap = real_swap
    swapped = swap_times[0]
    released = float(holder.communicate(timeout=60)[0].strip())
    check("a rebuild's swap waits for an active reader", swapped >= released)
    lm._compile = lambda binary, staged, directory, name, env: (
        lambda run: (open(directory / (name + ".olean"), "ab").write(b"\0"), run)[1])(
        original_compile(binary, staged, directory, name, env))
    refused("a rebuild that does not reproduce the artifacts is refused",
            lambda: lm.shared(LEAN, ("Top",), formal=racers, rebuild=True), "did not reproduce")
    lm._compile = original_compile
    check("the published entry survives a refused rebuild", use(race, racers).digests == before)
    check("no residue after a refused rebuild", not any((race / ".staging").iterdir()))
    real_exchange = lm._exchange_call
    for label, call, needle in (("a rebuild without an atomic exchange is refused", None, "unavailable"),
                                ("a rebuild whose atomic exchange fails is refused", lambda *a: (ctypes.set_errno(errno.EINVAL), -1)[1],
                                 "exchange failed")):
        lm._exchange_call = call
        refused(label, lambda: lm.shared(LEAN, ("Top",), formal=racers, rebuild=True), needle)
        lm._exchange_call = real_exchange
        check(label.replace("is refused", "keeps the published entry, sealed"),
              use(race, racers).digests == before and not any((race / ".staging").iterdir()) and
              ((race / race_key).stat().st_mode & 0o777) == 0o555)
    race_entry = race / race_key
    loosen(race_entry)
    (race_entry / "Base.olean").write_bytes(b"damaged")
    seal(race_entry)
    refused("a damaged entry is refused, not repaired, on use", lambda: use(race, racers), "recorded digests")
    lm.shared(LEAN, ("Top",), formal=racers, rebuild=True)
    check("an explicit rebuild replaces a damaged entry and logs it",
          builds(race)[-1]["replaced_damaged_entry"] is True and use(race, racers).digests == before)
    decoy = WORK / "decoy"
    shutil.copytree(race_entry, decoy)
    loosen(race_entry)
    os.rename(race_entry, WORK / "race-entry-real")
    race_entry.symlink_to(decoy)
    decoy_mode = decoy.stat().st_mode
    refused("a rebuild refuses an entry that is a symlink",
            lambda: lm.shared(LEAN, ("Top",), formal=racers, rebuild=True), "not a directory")
    check("the symlink target is untouched", decoy.stat().st_mode == decoy_mode and (decoy / "sources").is_dir())
    race_entry.unlink()
    os.rename(WORK / "race-entry-real", race_entry)
    seal(race_entry)
    stale = race / ".staging" / ("f" * 64 + ".old")
    stale.mkdir()
    os.utime(stale, (time.time() - 2 * lm.RESIDUE_SECONDS,) * 2)
    lm.shared(LEAN, ("Top",), formal=racers, rebuild=True)
    check("old residue of other keys is swept", not stale.exists())

    # --- Clean mode.
    os.environ["CRUST_LEAN_MODEL_MODE"] = "clean"
    os.environ["CRUST_LEAN_MODEL_CACHE"] = str(WORK / "unused-cache")
    private = lm.model_directory(LEAN, ("Top",), scratch=scratch_dir(), formal=formal)
    check("clean mode never creates the shared cache", not (WORK / "unused-cache").exists())
    check("clean mode reproduces the shared artifacts", private.digests == model.digests and private.key == key)
    refused("clean mode requires a scratch directory",
            lambda: lm.model_directory(LEAN, ("Top",), formal=formal), "scratch")
    os.environ["CRUST_LEAN_MODEL_MODE"] = "other"
    refused("an unknown mode is refused",
            lambda: lm.model_directory(LEAN, ("Top",), scratch=scratch_dir(), formal=formal), "must be")
    os.environ.pop("CRUST_LEAN_MODEL_MODE")

    # --- Receipt provenance and historical compatibility.
    fields = model.receipt()
    check("receipt provenance names identity, toolchain, sources and artifacts",
          set(fields) == {"key", "mode", "format", "toolchain", "modules", "artifacts", "artifacts_sha256"}
          and fields["artifacts"] == model.digests)
    check("a receipt model is independently reproduced", lm.reproduce(LEAN, fields, formal)["status"] == "reproduced")
    forged_artifacts = dict(fields["artifacts"], **{"Top.olean": "0" * 64})
    tampered = dict(fields, artifacts=forged_artifacts, artifacts_sha256=lm.artifact_digest(forged_artifacts))
    check("a receipt with different artifacts is reported as differing",
          lm.reproduce(LEAN, tampered, formal)["status"] == "differs")
    check("an inconsistent receipt record is reported",
          lm.reproduce(LEAN, dict(fields, artifacts_sha256="0" * 64), formal)["status"] == "inconsistent")
    check("linked-provider model records are found and reproduced",
          [r["status"] for r in lm.reproduce_receipt(LEAN, {"a": {"linked_lean_model": fields},
                                                            "b": {"lean_model": fields}}, formal)] == ["reproduced"])
    cli_tool = [sys.executable, ROOT / "src/contracts/lean_model.py", "--lean", LEAN, "--module", "Top",
                "--formal", formal, "reproduce"]
    new_receipt = WORK / "new-receipt.json"
    new_receipt.write_text(json.dumps({"witness": {"lean_model": fields}}))
    out = subprocess.run([*cli_tool, new_receipt], capture_output=True, text=True)
    check("the CLI reproduces a new receipt", out.returncode == 0 and json.loads(out.stdout)[0]["status"] == "reproduced")
    new_receipt.write_text(json.dumps({"witness": {"lean_model": tampered}}))
    out = subprocess.run([*cli_tool, new_receipt], capture_output=True, text=True)
    check("the CLI fails on a receipt whose model differs", out.returncode == 1)
    historical = sorted({*(ROOT / "tests/contracts").glob("*/receipts/**/*.json"),
                         *(ROOT / "tests/contracts").glob("*/r?-qualification.json")})
    old = [p for p in historical if not list(lm._find_models(json.loads(p.read_text())))]
    check("historical receipts without model provenance are present", len(old) >= 5)
    for receipt in old[:6]:
        out = subprocess.run([*cli_tool, receipt], capture_output=True, text=True)
        check(f"historical receipt {receipt.parent.name}/{receipt.name} is accepted as predating provenance",
              out.returncode == 0 and json.loads(out.stdout) == [lm.reproduce(LEAN, None)])
    check("historical receipts are byte-identical after the run",
          {str(p): lm._sha_bytes(p.read_bytes()) for p in old} == {k: v for k, v in HISTORICAL.items() if k in map(str, old)})
    status = subprocess.run(["git", "-C", ROOT, "rev-parse", "--is-inside-work-tree"], capture_output=True, text=True)
    if status.stdout.strip() == "true":
        status = subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--", *map(str, old)],
                                capture_output=True, text=True)
        check("historical receipts are unmodified in the checkout", status.returncode == 0 and status.stdout == "")

    # --- Isolated release runs.
    os.environ["CRUST_LEAN_RELEASE_PARENT"] = str(WORK / "scratch")
    probe = ("import os, sys, tempfile, pathlib\n"
             f"sys.path.insert(0, {str(ROOT / 'src/contracts')!r}); import lean_model as lm\n"
             "with tempfile.TemporaryDirectory() as s:\n"
             f"    m = lm.shared({str(LEAN)!r}, ('Top',), scratch=s, formal=pathlib.Path({str(formal)!r}))\n"
             "    assert os.environ['CRUST_LEAN_MODEL_PIN'].startswith(m.key)\n"
             f"    assert os.environ['CRUST_LEAN_MODEL_CACHE'] != {str(cache)!r}\n")
    rc = lm.release(LEAN, ("Top",), [sys.executable, "-c", probe], WORK / "release.json", formal=formal)
    result = json.loads((WORK / "release.json").read_text())
    check("an isolated release run succeeds with one build and passes verification",
          rc == 0 and len(result["builds"]) == 1 and result["post_run_verification"] == "passed")
    check("the release cache is removed afterwards", not list((WORK / "scratch").glob("crust-release.*")))
    tamper = ("import os, pathlib\n"
              "p = pathlib.Path(os.environ['CRUST_LEAN_MODEL_PATH_TOP']) / 'Base.olean'\n"
              "p.chmod(0o600); p.write_bytes(p.read_bytes() + b'x')\n")
    rc = lm.release(LEAN, ("Top",), [sys.executable, "-c", tamper], WORK / "release-bad.json", formal=formal)
    check("a release whose model changes during the run fails verification",
          rc == 70 and json.loads((WORK / "release-bad.json").read_text())["post_run_verification"] != "passed")
    tamper_entry = ("import os, pathlib\n"
                    f"e = pathlib.Path(os.environ['CRUST_LEAN_MODEL_CACHE']) / {key!r}\n"
                    "e.chmod(0o755); p = e / 'Base.olean'; p.chmod(0o600); p.write_bytes(p.read_bytes() + b'x')\n")
    rc = lm.release(LEAN, ("Top",), [sys.executable, "-c", tamper_entry], WORK / "release-entry.json", formal=formal)
    check("a release whose cache entry changes during the run fails verification",
          rc == 70 and json.loads((WORK / "release-entry.json").read_text())["post_run_verification"] != "passed")
    os.environ["CRUST_LEAN_RELEASE_PARENT"] = "/private/tmp"
    rc = lm.release(LEAN, ("Top",), [sys.executable, "-c", "pass"], WORK / "release-setup.json", formal=formal)
    check("a release that cannot be set up fails with a record",
          rc == 70 and "release failed" in json.loads((WORK / "release-setup.json").read_text())["post_run_verification"][0])
    check("a release restores the caller's environment", "CRUST_LEAN_MODEL_PIN" not in os.environ)

    for p in [WORK, *WORK.rglob("*")]:
        if p.is_dir() and not p.is_symlink():
            p.chmod(0o700)

print(f"{len(checks)} model cache checks passed")
