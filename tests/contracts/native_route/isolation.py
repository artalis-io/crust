"""N2 preliminary dependency isolation: the native configured route runs no other program.

This is preliminary dependency qualification, not N4 standalone qualification:
Python and Lean remain installed. The check has four parts:

- **Linkage.** The `crust` executable links no Python or Lean library.
- **Static check.** No source compiled into `crust` creates a process
  (`fork`, `exec*`, `posix_spawn`, `popen`, `system`).
- **Process creation denied.** `crust verify` and `crust compose` are run with
  creation of any new process denied: a process limit of zero (`RLIMIT_NPROC`)
  and, on macOS, a sandbox profile denying `process-fork`. A control shows that
  a program that does start a process fails under the same restriction. The
  native route must still produce its normal `native_verified` receipt.
- **Environment.** The native route runs with `PATH` emptied, so no
  interpreter or compiler could be found even if one were sought.
"""
import argparse
import json
import platform
import re
import resource
import subprocess
import sys
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--crust", required=True, type=Path)
opts = cli.parse_args()
root = Path(__file__).resolve().parents[3]
typed = root / "tests/contracts/typed_instances"
records = root / "tests/contracts/exported_records"
failures = []


def check(label, ok, detail=""):
    print(f"{'ok  ' if ok else 'FAIL'} {label}{': ' + detail if detail else ''}")
    if not ok:
        failures.append(label)


# Linkage.
tool = ["otool", "-L"] if platform.system() == "Darwin" else ["ldd"]
linked = subprocess.run([*tool, str(opts.crust)], capture_output=True, text=True).stdout
check("no Python or Lean library linked", not re.search(r"python|libpython|lean|libleanshared", linked, re.I),
      ", ".join(sorted({Path(l.split()[0]).name for l in
                            linked.splitlines()[1 if platform.system() == "Darwin" else 0:] if l.strip()})))

# Static: no process creation in the sources compiled into `crust`.
sources = [root / "src/frontend" / f for f in ("frontend.cpp", "native_route.cpp", "lowering.hpp", "database.cpp",
                                              "headers.cpp")] + \
          [root / "src/admission" / f for f in ("audit_consumer.hpp", "direct_return.hpp", "link_interface.hpp",
                                                "unused_enum.hpp")] + \
          [root / "src/kernel" / f for f in ("kernel.cpp", "reader.cpp", "scalar_cfg.cpp")] + \
          [root / "src/correspondence" / f for f in ("correspondence.cpp", "correspondence.hpp")]
pattern = re.compile(r"\b(fork|vfork|execv|execve|execvp|execl|execlp|posix_spawn|posix_spawnp|popen|system)\s*\(")
offending = [f"{p.name}:{n}" for p in sources if p.exists() for n, line in enumerate(p.read_text().splitlines(), 1)
             if pattern.search(line) and not line.strip().startswith("//")]
check("no process creation in the native route's sources", not offending, ", ".join(offending))

POOL_OUT = dict(allocator=0, discarded=[1], input=2, container="PoolBuf", first_member="base", alignment=8,
                descriptor="alloc", owned="data", extent="cap")
POOL_IN = dict(container="PoolBuf", first_member="base", alignment=8, descriptor="alloc", owned="data",
               nullable=True, extent="cap")
interfaces = json.loads((typed / "interfaces.json").read_text())
rows = json.loads(json.dumps(interfaces["pool"]))
acquire, = [r for r in rows if r["effect"] == "allocator_acquire"]
acquire["parameter"]["alignment"] = 16
rows += [{"function": "pool_valid", "linkage": "internal", "effect": "descriptor_query", "evidence": "definition",
          "parameter": {"descriptor": 0}},
         {"function": "pool_pair_make", "linkage": "external", "effect": "exported_record", "evidence": "definition",
          "parameter": POOL_OUT},
         {"function": "pool_pair_dispose", "linkage": "external", "evidence": "definition",
          "permissions": [{"parameter": 0, "permission": "owned"}], "effects": [{"consume": 0}],
          "result": {"void": True}, "entry": POOL_IN}]
import tempfile  # noqa: E402

with tempfile.TemporaryDirectory() as work:
    contracts = Path(work) / "pool.json"
    contracts.write_text(json.dumps(rows))
    single = Path(work) / "make.json"
    single.write_text(json.dumps([r for r in rows if r.get("function") != "pool_pair_dispose"]))
    inc = ["-I", str(records / "include"), "-I", str(typed / "include")]
    source = str(records / "fixtures/pool_pair.c")
    commands = {"verify": [str(opts.crust), "verify", "--function", "pool_pair_make", "--contracts", str(single), *inc, source],
                "compose": [str(opts.crust), "compose", "--producer", "pool_pair_make", "--consumer", "pool_pair_dispose",
                            "--contracts", str(contracts), *inc, source]}

    def no_processes():
        resource.setrlimit(resource.RLIMIT_NPROC, (0, 0))

    # The restriction is effective: a program that starts a process fails under it.
    control = subprocess.run(["/bin/sh", "-c", "/bin/echo spawned; true"], capture_output=True, text=True, preexec_fn=no_processes,
                             env={"PATH": ""})
    check("control: process creation is denied by the restriction", "spawned" not in control.stdout)
    for name, command in commands.items():
        run = subprocess.run(command, capture_output=True, text=True, preexec_fn=no_processes, env={"PATH": ""}, timeout=600)
        status = json.loads(run.stdout).get("status") if run.stdout.strip().startswith("{") else run.stderr[-200:]
        check(f"crust {name} with process creation denied (RLIMIT_NPROC=0, empty PATH)", status == "native_verified", str(status))
        if platform.system() == "Darwin":
            sandboxed = subprocess.run(["sandbox-exec", "-p", "(version 1)(allow default)(deny process-fork)", *command],
                                       capture_output=True, text=True, timeout=600)
            status = json.loads(sandboxed.stdout).get("status") if sandboxed.stdout.strip().startswith("{") else sandboxed.stderr[-200:]
            check(f"crust {name} under a sandbox denying process-fork", status == "native_verified", str(status))

if failures:
    raise SystemExit(f"{len(failures)} isolation checks failed: " + ", ".join(failures))
print("the native configured route runs without starting any other program")
