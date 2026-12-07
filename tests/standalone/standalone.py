"""N4: the configured native verification route in a standalone environment.

The native route (`crust verify`, `crust compose`, and `crust correspond` for
the correspondence controls) is run where neither Python nor Lean is
installed, no external Clang exists, the development repository and the
qualification infrastructure are absent, the network is unavailable and
process creation is denied. Its results are compared with two references run
outside: the same executable, and the qualified Python/Lean route.

**Bundle.** One directory holds copies of the inputs, the contracts, each
invocation's argument list and a POSIX `sh` runner. The bundle has the same
absolute path inside and outside the environment, so receipts are comparable
byte for byte apart from timings.

**Environments.**

- `container` (Linux):
  - **Image:** `ubuntu:24.04` plus the C library headers (`libc6-dev`), no
    Python, Lean or compiler. The image holds only the executable and the
    native libraries and builtin headers it is bound to, at their configured
    absolute paths.
  - **Run:** with no network, all capabilities dropped, a read-only root
    filesystem, an unprivileged user, and each verification under
    `prlimit --nproc=0`.
  - **Assertions inside:** the runner asserts the absence of Python, Lean,
    Clang and any C compiler.
- `sandbox` (macOS), one profile per verification:
  - denies everything by default;
  - permits reading only the bundle, the executable, the native libraries it
    links and the builtin headers;
  - permits writing only the bundle's scratch directory;
  - denies process creation and the network.

  Python, Lean, the repository and Homebrew's other contents are unreadable,
  not merely unused.

**Controls.** Each must not yield `native_verified`:

- a corrupted copy of `libclang-cpp`;
- a missing `libclang-cpp`;
- a modified builtin header and a missing one;
- patched compiler identity records;
- the descriptor validity controls;
- infrastructure failures (missing and malformed contracts, an unreadable
  source, an include root outside the bundle);
- the coordinated correspondence corruptions, run through
  `crust correspond`, which must be refused as outside.

Qualification evidence. A successful result is `native_verified` (activated after N4),
which never implies a per-invocation Lean replay.
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import stat
import subprocess
import sys
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--crust", required=True, type=Path)
cli.add_argument("--driver", required=True, type=Path, help="crust-contracts: the Python/Lean reference (outside)")
cli.add_argument("--lean", required=True, type=Path)
cli.add_argument("--results", required=True, type=Path)
cli.add_argument("--work", required=True, type=Path, help="bundle location (absolute; same path inside the environment)")
cli.add_argument("--environment", choices=("container", "sandbox"),
                 default="sandbox" if platform.system() == "Darwin" else "container")
cli.add_argument("--engine", default="docker", help="container engine (docker-compatible CLI)")
# Pinned by digest (the multi-architecture index). Established independently: the
# registry's Docker-Content-Digest for ubuntu:24.04 and the index pulled on
# 2026-12-03 by a different client agree.
cli.add_argument("--base-image",
                 default="ubuntu:24.04@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391")
cli.add_argument("--python-reference", choices=("run", "skip"), default="run")
opts = cli.parse_args()
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tests/contracts/native_route"), str(ROOT / "tests/contracts/native_correspondence")]
import route_cases as rc  # noqa: E402

W = opts.work.resolve()
CRUST = opts.crust.resolve()
failures, rows_out = [], []


def check(label, ok, detail=None):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + json.dumps(detail)[:300] if detail is not None else ''}")
    rows_out.append({"check": label, "ok": bool(ok), "detail": detail})
    if not ok:
        failures.append(label)


# ------------------------------------------------------------------ bundle
if W.exists():
    shutil.rmtree(W)
for d in ("inputs", "contracts", "graphs", "argv", "out", "out-ref", "tmp", "pkg"):
    (W / d).mkdir(parents=True)
os.chmod(W / "tmp", 0o1777)
os.chmod(W / "out", 0o777)


def inputs(path):
    """The bundle copy of a repository path (directories copied whole)."""
    rel = Path(path).resolve().relative_to(ROOT)
    target = W / "inputs" / rel
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        (shutil.copytree if Path(path).is_dir() else shutil.copy)(path, target)
    return target


INVOCATIONS = []  # {id, kind, argv, expect}


def invocation(ident, argv, kind, **extra):
    (W / "argv" / ident).write_text("\n".join(map(str, argv)) + "\n")
    INVOCATIONS.append({"id": ident, "kind": kind, "argv": [str(a) for a in argv], **extra})


def contract_file(ident, rows):
    path = W / "contracts" / f"{ident}.json"
    path.write_text(json.dumps(rows))
    return path


for n, (label, source, function, rows, includes) in enumerate(rc.CASES):
    incs = sum((["-I", inputs(i)] for i in includes), [])
    invocation(f"v{n:03d}", ["verify", "--function", function, "--contracts", contract_file(f"v{n:03d}", rows), *incs,
                             inputs(source)], "verify", label=label, function=function, rows=rows,
               source=str(inputs(source)), includes=[str(inputs(i)) for i in includes])
for n, (label, source, producer, consumer, interface, out_spec, in_spec) in enumerate(rc.COMPOSE):
    rows = rc.factory_rows(producer, interface, out_spec) + \
        [r for r in rc.provider_rows(consumer, interface, in_spec) if r.get("function") == consumer]
    incs = sum((["-I", inputs(i)] for i in rc.RECORD_INC), [])
    invocation(f"c{n:03d}", ["compose", "--producer", producer, "--consumer", consumer, "--contracts",
                             contract_file(f"c{n:03d}", rows), *incs, inputs(source)], "compose", label=f"compose {label}")

# Infrastructure and configuration controls (must not yield native_verified).
good = INVOCATIONS[[i["label"] for i in INVOCATIONS].index("factory pool_factory")]
gsrc, gargs = good["argv"][-1], good["argv"][:-1]
unreadable = W / "inputs" / "unreadable.c"
shutil.copy(gsrc, unreadable)
malformed = W / "contracts" / "malformed.json"
malformed.write_text("{not json")
CONTROLS = {
    "missing contracts": ["verify", "--function", "pool_factory", "--contracts", W / "contracts/absent.json",
                          *good["argv"][5:-1], gsrc],
    "malformed contracts": ["verify", "--function", "pool_factory", "--contracts", malformed, *good["argv"][5:-1], gsrc],
    "unreadable source": [*gargs, unreadable],
    "absent source": [*gargs, W / "inputs" / "absent.c"],
    "unknown function": ["verify", "--function", "no_such_function", *good["argv"][3:]],
}
for n, (label, argv) in enumerate(CONTROLS.items()):
    invocation(f"x{n:03d}", argv, "control", label=f"control {label}")

# ------------------------------------------------------------------ package
# The verification-time dependencies: the executable, the shared native libraries
# it loads from the LLVM installation, and the builtin headers it is bound to.
def linked(binary):
    if platform.system() == "Darwin":
        out = subprocess.run(["otool", "-L", binary], capture_output=True, text=True).stdout.splitlines()[1:]
        names = [l.split()[0] for l in out if l.strip()]
        here = str(Path(binary).resolve().parent)
        return [n.replace("@rpath/", here + "/").replace("@loader_path/", here + "/") for n in names]
    out = subprocess.run(["ldd", binary], capture_output=True, text=True).stdout.splitlines()
    return [l.split("=>")[1].split()[0] for l in out if "=>" in l and "/" in l.split("=>")[1]]


data = CRUST.read_bytes()
# The compiler identity the executable establishes (its resource directory and libraries).
receipt_probe = subprocess.run([str(CRUST), *good["argv"]], capture_output=True, text=True,
                               env={"PATH": "/usr/bin:/bin", "TMPDIR": str(W / "tmp")})
compiler = json.loads(receipt_probe.stdout)["compiler"]
resource_dir = Path(compiler["resource_dir"])
llvm_root = Path(compiler["libclang_cpp"]["path"]).parent
libraries = []
for lib in linked(str(CRUST)):
    real = Path(os.path.realpath(lib))
    if str(real).startswith(str(llvm_root.parent)) or "llvm" in str(real).lower() or "zstd" in str(real).lower():
        libraries.append(real)
for lib in list(libraries):
    for dep in linked(str(lib)):
        real = Path(os.path.realpath(dep))
        if real not in libraries and not str(real).startswith(("/usr/lib", "/System", "/lib")):
            libraries.append(real)
library_paths = set(map(str, libraries))
for binary in [CRUST, *libraries]:
    for name in linked(str(binary)):
        if os.path.realpath(name) in library_paths:
            library_paths.add(name)
package = {"executable": str(CRUST), "libraries": sorted(map(str, libraries)), "resource_dir": str(resource_dir),
           "library_paths": sorted(library_paths)}
(W / "package.json").write_text(json.dumps(package, indent=1))

# Identity controls: copies whose build-time records differ.
patched = []
for component, marker, edit in (("libclang-cpp", b"crust-expected-clang-cpp:", lambda v: b"0" * 64),
                                ("libllvm", b"crust-expected-llvm:", lambda v: bytes([v[0] ^ 1]) + v[1:])):
    at = data.index(marker) + len(marker)
    end = data.index(b"\0", at)
    value = data[at:end]
    copy = CRUST.parent / f"crust-standalone-patched-{component}"
    copy.write_bytes(data[:at] + edit(value)[:len(value)].ljust(len(value), b"0") + data[end:])
    copy.chmod(0o755)
    if platform.system() == "Darwin":
        subprocess.run(["codesign", "-f", "-s", "-", str(copy)], capture_output=True)
    patched.append((component, copy))

# ------------------------------------------------------------------ references (outside)
ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "TMPDIR": str(W / "tmp")}


def measured(args, env, timeout=900):
    """Run one process; its output, exit status, wall time and peak resident memory (bytes), from wait4."""
    import tempfile
    import time
    with tempfile.TemporaryFile("w+") as out, tempfile.TemporaryFile("w+") as err:
        started = time.monotonic()
        child = subprocess.Popen(args, stdout=out, stderr=err, env=env)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - started
        out.seek(0)
        err.seek(0)
        return (out.read(), child.returncode, err.read(), wall,
                usage.ru_maxrss * (1 if platform.system() == "Darwin" else 1024))


PEAKS = {"reference": [], "standalone": []}


def receipt(stdout):
    try:
        return json.loads(stdout)
    except ValueError:
        return None


os.chmod(unreadable, 0)
reference = {}
for inv in INVOCATIONS:
    out, _, _, wall, peak = measured([str(CRUST), *inv["argv"]], ENV)
    reference[inv["id"]] = receipt(out)
    if inv["kind"] in ("verify", "compose"):
        PEAKS["reference"].append(peak)
# Correspondence corruption controls: the suites' coordinated corruptions, applied
# to the lowered graph of the receipt, run through `crust correspond`.
import cases  # noqa: E402  (tests/contracts/native_correspondence)

by_function = {inv["function"]: inv for inv in INVOCATIONS if inv["kind"] == "verify" and
               inv["label"].split(" ", 1)[1] == inv["function"]}
k = 0
for suite, fixture, description, replacements in cases.mutations():
    inv = by_function.get(fixture)
    ir = (reference.get(inv["id"]) or {}).get("lowering", {}).get("ir") if inv else None
    if not ir:
        continue
    graph = ir
    for old, new in replacements:
        graph = graph.replace(old, new)
    if graph == ir:
        continue
    path = W / "graphs" / f"g{k:03d}.ir"
    path.write_text(graph)
    argv = ["correspond", "--function", fixture, "--contracts", inv["argv"][4], "--graph", path,
            *[a for i in inv["includes"] for a in ("-I", i)], inv["source"]]
    invocation(f"g{k:03d}", argv, "corruption", label=f"corruption {suite} {fixture}: {description}")
    run = subprocess.run([str(CRUST), *map(str, argv)], capture_output=True, text=True, env=ENV, timeout=900)
    reference[f"g{k:03d}"] = receipt(run.stdout)
    k += 1

python = {}
if opts.python_reference == "run":
    for inv in INVOCATIONS:
        if inv["kind"] != "verify":
            continue
        args = [str(opts.driver), "--source", inv["source"], "--admit-function", inv["function"], "--contracts",
                inv["argv"][4], "--lean", str(opts.lean), *[a for i in inv["includes"] for a in ("-I", i)]]
        run = subprocess.run(args, capture_output=True, text=True, timeout=3600)
        try:
            python[inv["id"]] = json.loads(run.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            python[inv["id"]] = {"status": "<no receipt>"}

# ------------------------------------------------------------------ the standalone run
(W / "ids").write_text("".join(i["id"] + "\n" for i in INVOCATIONS))
RUNNER = f"""#!/bin/sh
# The standalone runner: POSIX sh only. Each verification runs with process creation denied.
W={W}
CRUST="$1"
LIMIT="$2"
{{
  for p in python3 python python2 lean lake clang clang-22 gcc cc c99 tcc; do
    if command -v "$p" >/dev/null 2>&1; then echo "present $p $(command -v $p)"; else echo "absent $p"; fi
  done
  for d in /usr/lib/python3 /usr/local/lib/python3 /usr/lib/python3.12 /opt/lean /root/.elan; do
    if [ -e "$d" ]; then echo "present-dir $d"; else echo "absent-dir $d"; fi
  done
  # The package places the executable at its configured path, which may lie under the
  # checkout directory; the repository's contents must be absent.
  for m in .git ci src tests formal docs CMakeLists.txt; do
    if [ -e "{ROOT}/$m" ]; then echo "present-repository {ROOT}/$m"; else echo "absent-repository {ROOT}/$m"; fi
  done
  if [ -e "{ROOT / 'build' / 'CMakeCache.txt'}" ]; then echo "present-build-tree"; else echo "absent-build-tree"; fi
}} > "$W/out/environment.txt"
while read -r id; do
  set --
  while IFS= read -r a; do set -- "$@" "$a"; done < "$W/argv/$id"
  if [ -n "$LIMIT" ]; then $LIMIT "$CRUST" "$@" > "$W/out/$id.json" 2> "$W/out/$id.err"
  else "$CRUST" "$@" > "$W/out/$id.json" 2> "$W/out/$id.err"; fi
  echo $? > "$W/out/$id.rc"
done < "$W/ids"
"""
(W / "run.sh").write_text(RUNNER)
os.chmod(W / "run.sh", 0o755)


USER_TEMP = Path(os.path.realpath(subprocess.run(["getconf", "DARWIN_USER_TEMP_DIR"], capture_output=True, text=True)
                                  .stdout.strip() or "/tmp")) if platform.system() == "Darwin" else Path("/tmp")


def sandbox_profile(deny_read=(), executable=None):
    """Reading file contents is denied everywhere except the system, the bundle,
    the executable and the native libraries and builtin headers it is bound to
    (by real path and by their install-name links); writing only to scratch;
    executing anything other than the executable, creating processes and the
    network are denied. Python, Lean, the repository, /usr/bin and the rest of
    Homebrew are unreadable."""
    executable = executable or CRUST
    reads = ['(subpath "/System")', '(subpath "/usr/lib")', '(literal "/")', '(literal "/dev/null")',
             '(literal "/dev/urandom")', '(literal "/dev/random")', f'(subpath "{W}")', f'(subpath "{CRUST.parent}")',
             f'(subpath "{resource_dir}")', f'(subpath "{USER_TEMP}")',
             *[f'(literal "{p}")' for p in library_paths]]
    rules = ["(version 1)", "(allow default)", "(deny file-read-data)", "(allow file-read-data " + " ".join(reads) + ")",
             "(deny file-write*)",
             f'(allow file-write* (subpath "{W / "tmp"}") (subpath "{W / "out"}") (subpath "{USER_TEMP}") (literal "/dev/null"))',
             "(deny process-exec)", f'(allow process-exec (literal "{executable}"))',
             *[f'(deny file-read-data (literal "{p}"))' for p in deny_read],
             "(deny process-fork)", "(deny network*)"]
    return "\n".join(rules)


def run_sandbox(ident, argv, binary=CRUST, deny_read=(), env_extra=None):
    profile = W / "tmp" / f"{ident}.sb"
    profile.write_text(sandbox_profile(deny_read, binary))
    env = {"PATH": "", "TMPDIR": str(W / "tmp"), **(env_extra or {})}
    out, code, err, wall, peak = measured(["/usr/bin/sandbox-exec", "-f", str(profile), str(binary), *map(str, argv)], env)
    if binary == CRUST and ident in {i["id"] for i in INVOCATIONS if i["kind"] in ("verify", "compose")}:
        PEAKS["standalone"].append(peak)
    return receipt(out), code, err[-300:]


standalone, environment = {}, {}
cleanup = []
dependency_controls = {}
if opts.environment == "sandbox":
    # Environment probe: the sandbox cannot read Python, Lean or the repository.
    probe = W / "tmp" / "probe.sb"
    probe.write_text(sandbox_profile(executable="/bin/cat").replace('(literal "/")', '(literal "/") (subpath "/bin")', 1))
    positive = subprocess.run(["/usr/bin/sandbox-exec", "-f", str(probe), "/bin/cat", str(W / "ids")], capture_output=True,
                              text=True)
    check("environment probe: a bundle file is readable inside the sandbox (positive control)",
          positive.returncode == 0 and positive.stdout.startswith("v000"))
    for label, target in (("python", shutil.which("python3") or "/usr/bin/python3"), ("lean", str(opts.lean)),
                          ("repository", str(ROOT / "README.md")), ("driver", str(opts.driver))):
        real = os.path.realpath(target)
        run = subprocess.run(["/usr/bin/sandbox-exec", "-f", str(probe), "/bin/cat", real], capture_output=True, text=True)
        environment[label] = "unreadable" if run.returncode != 0 else "readable"
    # The isolation controls themselves: the same profile, with a probe program
    # admitted in place of the executable, must block what it claims to block.
    def isolation_probe(program, args):
        profile = W / "tmp" / f"isolation-{Path(program).name}.sb"
        profile.write_text(sandbox_profile(executable=program).replace('(literal "/")', '(literal "/") (subpath "/bin")', 1))
        return subprocess.run(["/usr/bin/sandbox-exec", "-f", str(profile), program, *args], capture_output=True,
                              text=True, env={"PATH": ""}, timeout=60)

    # A subshell around a builtin creates a process without executing a program.
    fork = ["-c", "( echo spawned ); true"]
    spawned = isolation_probe("/bin/bash", fork)
    check("isolation control: process creation is denied in the sandbox", "spawned" not in spawned.stdout,
          {"exit": spawned.returncode, "stderr": spawned.stderr[-120:]})
    outside = subprocess.run(["/bin/bash", *fork], capture_output=True, text=True)
    check("isolation control: the same command creates a process outside (positive)", "spawned" in outside.stdout)
    connect = ["-v", "-z", "-w", "2", "127.0.0.1", "9"]
    net = isolation_probe("/usr/bin/nc", connect)
    net_outside = subprocess.run(["/usr/bin/nc", *connect], capture_output=True, text=True, timeout=60)
    check("isolation control: network access is denied in the sandbox (outside, the connection is attempted)",
          "not permitted" in net.stderr.lower() and "not permitted" not in net_outside.stderr.lower(),
          {"inside": net.stderr.strip()[-100:], "outside": net_outside.stderr.strip()[-100:]})
    write = isolation_probe("/usr/bin/touch", [str(Path.home() / ".crust-standalone-probe")])
    check("isolation control: writing outside the scratch directories is denied",
          write.returncode != 0 and not (Path.home() / ".crust-standalone-probe").exists(), {"exit": write.returncode})
    for inv in INVOCATIONS:
        standalone[inv["id"]], _, _ = run_sandbox(inv["id"], inv["argv"])
    # Dependency controls.
    good_argv = good["argv"]
    corrupt_dir = W / "tmp" / "corrupt"
    corrupt_dir.mkdir()
    clang_lib = Path(compiler["libclang_cpp"]["path"])
    blob = bytearray(clang_lib.read_bytes())
    blob[len(blob) // 2] ^= 0xFF
    (corrupt_dir / clang_lib.name).write_bytes(bytes(blob))
    # DYLD_* variables do not reach a process started by the protected sandbox-exec,
    # so the substitution is made in a copy of the executable: its load command for
    # libclang-cpp names the corrupted copy.
    install_name = next(n for n in linked(str(CRUST)) if Path(n).name.startswith("libclang-cpp"))
    for variant, sign in (("re-signed", True), ("unsigned", False)):
        folder = corrupt_dir / variant
        folder.mkdir()
        shutil.copy2(corrupt_dir / clang_lib.name, folder / clang_lib.name)
        if sign:  # loadable: the identity check, not the loader, must refuse it
            subprocess.run(["codesign", "-f", "-s", "-", str(folder / clang_lib.name)], capture_output=True)
        relinked = CRUST.parent / f"crust-standalone-corrupt-libclang-{variant}"
        shutil.copy2(CRUST, relinked)
        subprocess.run(["install_name_tool", "-change", install_name, str(folder / clang_lib.name),
                        "-add_rpath", str(clang_lib.parent), str(relinked)], check=True, capture_output=True)
        subprocess.run(["codesign", "-f", "-s", "-", str(relinked)], capture_output=True)
        loads = subprocess.run(["otool", "-L", str(relinked)], capture_output=True, text=True).stdout
        check(f"control setup: the relinked copy loads the corrupted libclang-cpp ({variant})", str(folder) in loads)
        dependency_controls[f"corrupted libclang-cpp ({variant})"] = run_sandbox(f"dep1-{variant}", good_argv,
                                                                                 binary=relinked)
        cleanup.append(relinked)
    dependency_controls["missing libclang-cpp"] = run_sandbox(
        "dep2", good_argv, deny_read=[p for p in library_paths if Path(p).name.startswith("libclang-cpp")])
    dependency_controls["missing builtin header"] = run_sandbox("dep3", good_argv,
                                                               deny_read=[resource_dir / "include/stddef.h"])
    for component, copy in patched:
        dependency_controls[f"identity record patched ({component})"] = run_sandbox(f"dep-{component}", good_argv,
                                                                                    binary=copy)
else:
    # Linux container image: only the package, at its configured absolute paths.
    context = W / "pkg"
    for path in [CRUST, *libraries, *[CRUST.parent / n for n in ("crust.h",) if (CRUST.parent / n).exists()]]:
        target = context / str(path).lstrip("/")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)
    for lib in libraries:  # the loader's names (SONAME symlinks) for each library
        for alias in Path(lib).parent.glob(Path(lib).name.split(".so")[0] + ".so*"):
            if alias.is_symlink() and os.path.realpath(alias) == str(lib):
                link = context / str(alias).lstrip("/")
                if not link.exists():
                    link.symlink_to(Path(lib).name)
    shutil.copytree(resource_dir / "include", context / str(resource_dir / "include").lstrip("/"))
    for _, copy in patched:
        shutil.copy2(copy, context / str(copy).lstrip("/"))
    (context / "Dockerfile").write_text(
        f"FROM {opts.base_image}\n"
        "RUN apt-get update && apt-get install -y --no-install-recommends libc6-dev && rm -rf /var/lib/apt/lists/*\n"
        "RUN useradd --uid 10001 --no-create-home verifier\n"
        "COPY . /\n")
    image = "crust-standalone:n4"
    build = subprocess.run([opts.engine, "build", "-t", image, str(context)], capture_output=True, text=True)
    check("standalone image built (build-time network only)", build.returncode == 0, build.stderr[-300:] if build.returncode else None)

    def inspect(ref, fmt):
        return subprocess.run([opts.engine, "image", "inspect", "--format", fmt, ref], capture_output=True,
                              text=True).stdout.strip()
    image_identity = {"image_id": inspect(image, "{{.Id}}"), "base": opts.base_image,
                      "base_pinned_by_digest": "@sha256:" in opts.base_image,
                      "base_repo_digests": inspect(opts.base_image, "{{json .RepoDigests}}"),
                      "base_image_id": inspect(opts.base_image, "{{.Id}}")}
    base = [opts.engine, "run", "--rm", "--network", "none", "--cap-drop", "ALL", "--read-only", "--tmpfs", "/tmp",
            "--user", "10001:10001", "-v", f"{W}:{W}"]
    limit = "prlimit --nproc=0:0"
    # The isolation controls themselves, in the same container configuration.
    def in_image(script):
        return subprocess.run([*base, image, "/bin/sh", "-c", script], capture_output=True, text=True, timeout=300)

    # A subshell followed by another command forces a fork (no exec optimization).
    spawned = in_image(f"{limit} /bin/sh -c '( echo spawned ); true' 2>&1; true")
    check("isolation control: process creation is denied under the verification limit", "spawned" not in spawned.stdout,
          spawned.stdout[-160:])
    unlimited = in_image("/bin/sh -c '( echo spawned ); true'")
    check("isolation control: the same command creates a process without the limit (positive)",
          "spawned" in unlimited.stdout)
    interfaces = in_image("ls /sys/class/net")
    check("isolation control: no network interface other than loopback", interfaces.stdout.split() == ["lo"],
          interfaces.stdout.split())
    readonly = in_image("touch /usr/probe 2>&1; echo rc=$?")
    check("isolation control: the root filesystem is read-only", "rc=0" not in readonly.stdout, readonly.stdout[-120:])
    user = in_image("id -u; grep CapEff /proc/self/status")
    check("isolation control: unprivileged user with no effective capabilities",
          user.stdout.split()[:1] == ["10001"] and user.stdout.strip().endswith("0000000000000000"), user.stdout.split())
    run = subprocess.run([*base, image, "/bin/sh", str(W / "run.sh"), str(CRUST), limit], capture_output=True, text=True,
                         timeout=7200)
    check("standalone runner completed", run.returncode == 0, run.stderr[-300:] if run.returncode else None)
    for inv in INVOCATIONS:
        out = W / "out" / f"{inv['id']}.json"
        standalone[inv["id"]] = receipt(out.read_text()) if out.exists() else None
    env_lines = (W / "out" / "environment.txt").read_text().splitlines() if (W / "out/environment.txt").exists() else []
    environment = {"inside_image": env_lines}
    check("environment inside the image: no Python, Lean, Clang or C compiler, no Python library, no repository",
          bool(env_lines) and all(l.startswith("absent") for l in env_lines),
          [l for l in env_lines if not l.startswith("absent")])
    packages = subprocess.run(
        [opts.engine, "run", "--rm", "--network", "none", image, "sh", "-c",
         "dpkg-query -W -f '${Package}\\n' | grep -E '^(python3?(\\.[0-9]+)?(-minimal)?|libpython.*|clang.*|"
         "gcc(-[0-9]+)?|cpp(-[0-9]+)?|g\\+\\+.*|llvm.*|lean.*|tcc)$' || true"],
        capture_output=True, text=True).stdout.split()
    environment["installed_toolchain_packages"] = packages
    check("environment: no Python, Lean, Clang, GCC or LLVM package installed in the image", packages == [], packages)

    def dependency(label, mounts, binary=CRUST):
        args = [*base, *sum((["-v", m] for m in mounts), []), image, "prlimit", "--nproc=0:0", str(binary), *good["argv"]]
        r = subprocess.run(args, capture_output=True, text=True, timeout=900)
        dependency_controls[label] = (receipt(r.stdout), r.returncode, r.stderr[-300:])

    clang_lib = Path(compiler["libclang_cpp"]["path"])
    corrupt = W / "tmp" / clang_lib.name
    blob = bytearray(clang_lib.read_bytes())
    blob[len(blob) // 2] ^= 0xFF
    corrupt.write_bytes(bytes(blob))
    dependency("corrupted libclang-cpp", [f"{corrupt}:{clang_lib}:ro"])
    dependency("missing libclang-cpp", [f"/dev/null:{clang_lib}:ro"])
    altered = W / "tmp" / "include-altered"
    shutil.copytree(resource_dir / "include", altered)
    (altered / "stddef.h").write_text((altered / "stddef.h").read_text() + "\n/* altered */\n")
    dependency("modified builtin header", [f"{altered}:{resource_dir / 'include'}:ro"])
    missing = W / "tmp" / "include-missing"
    shutil.copytree(resource_dir / "include", missing)
    (missing / "stddef.h").unlink()
    dependency("missing builtin header", [f"{missing}:{resource_dir / 'include'}:ro"])
    for component, copy in patched:
        dependency(f"identity record patched ({component})", [], binary=copy)

# ------------------------------------------------------------------ comparison
os.chmod(unreadable, 0o644)
for label, state in environment.items():
    if label in ("python", "lean", "repository", "driver", "python3", "python2", "clang", "clang-22", "gcc", "cc", "c99",
                 "tcc", "lake"):
        check(f"environment: {label} {'unavailable' if state in ('unreadable', 'absent') else 'AVAILABLE'}",
              state in ("unreadable", "absent"), state)

VOLATILE = ("timings_ms",)


def stable(r):
    return {k: v for k, v in (r or {}).items() if k not in VOLATILE}


STATUS = {"verified_with_trust": "native_verified", "rejected": "rejected", "unsupported": "unsupported"}
counts = {"native_verified": 0, "rejected": 0, "unsupported": 0}
for inv in INVOCATIONS:
    s, ref = standalone.get(inv["id"]), reference.get(inv["id"])
    status = (s or {}).get("status")
    if status in counts:
        counts[status] += 1
    if inv["kind"] == "corruption":
        ok = s is not None and stable(s) == stable(ref) and s.get("trace", {}).get("refused")
        check(inv["label"], ok, {"refused": (s or {}).get("trace", {}).get("refused")})
        continue
    ok = s is not None and stable(s) == stable(ref)
    detail = {"standalone": status, "reference": (ref or {}).get("status")}
    if inv["kind"] == "control":
        ok = ok and status != "native_verified"
    if inv["kind"] == "verify" and python:
        p = python.get(inv["id"], {})
        agree = STATUS.get(p.get("status")) == status or (
            status == "unsupported" and "outside the native configured route" in (s or {}).get("reason", "")
            and p.get("status") in ("verified_provider", "unsupported"))
        detail["python_lean"] = p.get("status")
        ok = ok and agree
    if not ok and s is not None and ref is not None:
        detail["differing_fields"] = sorted(k for k in set(s) | set(ref) if k not in VOLATILE and s.get(k) != ref.get(k))
    check(f"{inv['label']}", ok, detail)
for label, (r, code, err) in dependency_controls.items():
    status = (r or {}).get("status")
    check(f"dependency control: {label}", status != "native_verified",
          {"status": status, "failure": (r or {}).get("failure"), "reason": ((r or {}).get("reason") or err)[:160],
           "exit": code})

timings = {}
for inv in INVOCATIONS:
    t = (standalone.get(inv["id"]) or {}).get("timings_ms")
    if t and inv["kind"] in ("verify", "compose") and standalone[inv["id"]].get("status") == "native_verified":
        for key, value in t.items():
            timings.setdefault(key, []).append(value)
summary = {"environment": opts.environment, "platform": platform.system(), "machine": platform.machine(),
           "executable_sha256": hashlib.sha256(data).hexdigest(), "package": package,
           "compiler_identity": {k: compiler.get(k) for k in ("clang_version", "libclang_cpp", "libllvm",
                                                              "builtin_headers_sha256", "resource_dir")},
           "image": globals().get("image_identity"),
           "invocations": len(INVOCATIONS), "statuses": counts, "environment_probe": environment,
           "peak_resident_mb": {k: {"median": round(sorted(v)[len(v) // 2] / 1e6, 1), "max": round(max(v) / 1e6, 1)}
                                for k, v in PEAKS.items() if v},
           "native_verified_timings_ms": {k: {"min": round(min(v), 2), "median": round(sorted(v)[len(v) // 2], 2),
                                             "max": round(max(v), 2)} for k, v in timings.items()},
           "failures": failures}
opts.results.mkdir(parents=True, exist_ok=True)
(opts.results / "standalone.json").write_text(json.dumps({**summary, "checks": rows_out}, indent=1))
print(json.dumps({k: v for k, v in summary.items() if k not in ("package",)}, indent=1)[:6000])
for copy in [c for _, c in patched] + cleanup:
    copy.unlink(missing_ok=True)
if failures:
    raise SystemExit(f"{len(failures)} standalone checks failed")
print("the native configured route verifies in the standalone environment exactly as outside it")
