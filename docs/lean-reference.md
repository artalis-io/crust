# The compiled Lean reference

The Lean reference model (`formal/lean/ResourceCFG.lean` and its import `Ownership.lean`) is the independent
judge that the reference route replays every graph against. It can run in two ways:
- **interpreted:** `lean --run`, as it always has;
- **compiled:** the identical Lean program, translated to C by Lean's own code generator and built as a native
  executable.

No definition, admission condition, verification algorithm, theorem, axiom, transition semantics, trusted premise
or receipt meaning differs between the two. The native C++ kernel takes no part in either.

**Execution mode** (`CRUST_LEAN_REFERENCE_MODE`):
- `compiled`, the default for the route's routine replays (`witness.py`, `linked_provider.py`);
- `interpreted`, always available.

Proof checking is not an execution of either mode. The certificate replays (`lean Provider.lean`, function proofs)
and every theorem and kernel witness are checked by Lean's elaborator and kernel, as before.

Implementation: `src/contracts/lean_reference.py`. Release integration: `src/contracts/lean_model.py` (`release`).
Standing qualification: `tests/contracts/lean_reference/differential.py`, registered as
`platform/lean-reference-differential`.

## Build procedure

The executable is built from a pinned `lean_model` entry: the compiled `.olean` modules together with the exact
sources they were compiled from, bound by the model key.

1. **Code generation.** For each module of the entry, dependencies first, `lean -c <Module>.c <Module>.lean` runs on
   the entry's recorded source, with the entry on the search path. The source is checked against the entry's digest
   before use.
2. **Compilation.** Objects are built with the toolchain's C driver: `leanc -c -O3 -DNDEBUG`, plus
   `-mmacosx-version-min=<SDK version>` on macOS. Without that flag the toolchain driver stamps objects for macOS
   "99.0" and the platform linker warns.
3. **Linking**, by platform:
   - **Linux:** the toolchain's own driver, `leanc` (its bundled `ld.lld`).
   - **macOS:** Apple's `ld64` through `xcrun clang++`, with `-isysroot <SDK>`, the same deployment target and the
     toolchain's static runtime libraries (`leancpp Init Std Lean leanrt Lake gmp uv`, the set `leanc
     --print-ldflags` names).
4. **Identity.** A canonical JSON document, `identity.json`, binds:
   - the format (`crust-lean-reference/1`);
   - the model entry's key and artifact digests, which bind the Lean toolchain (its binaries and libraries) and every
     module source;
   - the code-generation command and the `lean` binary's digest;
   - each generated C file's digest;
   - the C driver's digest, flags and `--print-cflags`;
   - the link driver's and the linker's identities, versions and digests, the SDK version, the flags and each
     runtime library's digest;
   - the target (system, machine, triple, OS release);
   - the executable's digest.

   The SHA-256 of this document is the reference's identity.

**Why macOS needs the platform linker.** The Lean 4.19.0 toolchain links Mach-O executables with its bundled
`ld64.lld`. The executable it produces has a `__DATA_CONST` segment without the `SG_READ_ONLY` flag, and dyld on
macOS 26 refuses to load it:

```
dyld: __DATA_CONST segment missing SG_READ_ONLY flag
```

Apple's `ld64`, the platform's supported linker, produces a loadable executable from the same objects. This is
explicit configuration: the link step names its tools, and they are recorded in the identity. It is not a local
workaround.

**Build time** (recorded separately from replay time, in `build-times.json`):

| Platform | Code generation | Compilation | Linking |
|---|---|---|---|
| macOS ARM64 | 266–537 s | 263–295 s | under 1 s |
| Linux aarch64 (container) | 340–384 s | 352–389 s | under 1 s |

Code generation re-elaborates the model; its range reflects machine load. A release run builds the reference once.
Development use caches it by identity.

## Identity at use; stale or mismatched references refused

`lean_reference.verify` accepts a reference only if all of these hold:
- its identity document's model key and artifact digests are the pinned model's;
- the executable's actual digest is the recorded one;
- in a release run, the document's digest is the run's pin.

A release (`lean_model.py release`) builds the reference once, before the command:
- it exports the directory and the pin (`CRUST_LEAN_REFERENCE_DIR`, `CRUST_LEAN_REFERENCE_PIN`);
- it verifies the reference again after the command, so a change during the run invalidates the run.

Outside a release, references are cached by identity under `CRUST_LEAN_REFERENCE_CACHE` (private, 0700) and
verified at every use. The standing check refuses each of these as a control:
- an altered executable;
- an identity naming another model;
- another format;
- another pin;
- an unknown execution mode.

## Reproducibility

**What is fixed:** the build inputs are fixed and recorded (above).

**Byte-identical executables, demonstrated per platform.** Two independent builds on the same host and toolchain,
in different directories, produced:

| Platform | Generated C | Executable | Identity document |
|---|---|---|---|
| macOS 26.2, ARM64, Apple ld64 1230.1 | identical | identical: `31dd5918cc7a88b9…` | identical |
| Linux aarch64, Ubuntu 24.04, glibc 2.39, the toolchain's `ld.lld` | identical | identical: `4896ecc1e13c7506…`, three builds across two container runs | identical |

**Not claimed:**
- byte-identity across different hosts, OS releases, SDKs or system linkers;
- identity between platforms. The executables differ by construction.

## Trusted execution boundary

| Layer | What it establishes | Trusted for it |
|---|---|---|
| Formal model soundness | the theorems over the model's definitions (`ResourceCFG.lean`) | the theorem statements; the audited axioms (`propext`, `Quot.sound`, and the recorded historical `Classical.choice` uses) |
| Lean proof-kernel checking | that every proof, certificate and kernel witness is correct | Lean's kernel |
| Interpreted model execution | the verdicts the definitions compute on a given graph | Lean's elaborator and compiler front end (to IR), the IR interpreter, the Lean runtime and the natively compiled core library |
| Compiled model execution | the same verdicts, from native code | everything the interpreted mode trusts up to IR, plus: Lean's C code generator (EmitC), the C compiler (the toolchain's clang through `leanc`, `-O3`), the linker (Apple ld64 or `ld.lld`), the static runtime libraries, the system C/C++ runtime and the identity checks of `lean_reference` |
| Native C++ implementation | the native route's verdicts (`crust-ir`, `crust verify`) | the C++ compiler and the implementation; qualified by differential checks against Lean, not by proof |
| Source correspondence | that a graph describes the C source it came from | the two independent correspondence checkers (Python and native) and Clang's AST |

**What the execution-mode differential shows and doesn't.**
- It shows that, on its corpus, the compiled and interpreted executions of the same model print the same bytes and
  exit statuses.
- It does not prove the code generator, the C compiler or the linker correct, and it does not extend beyond the
  inputs executed.
- Theorem checking is never replaced by running compiled verifier code. Kernel-checked witnesses (`L3Witness`,
  `M1Witness`), interpreter-evaluated evidence (`NonVacuity.lean`) and compiled-executed replays are distinct kinds
  of evidence and are reported as such.

## Execution-mode differential qualification

**Historical evidence (2026-12-17, `ci/evidence/m1.1-2026-12-17/performance/diff/`).** Every summary and case of the
dispatch graph suite was compared:
- 104 comparisons, all byte-identical;
- interpreted 4,472 s, compiled 351 s.

**The standing check (`platform/lean-reference-differential`), bounded.** Its corpus:
- the production on_body caller: invocation, return states, its provider's summary;
- the nested M1 chain: f's invocation and return states, h's invocation and summary, g's and feed_impl's summaries;
- 11 dispatch-suite cases (accepted, rejected and unsupported), with return states where accepted;
- 5 malformed inputs;
- the route's typed-CFG witness commands (`admit-report`, `admit-complete`) on kernel facts for two committed
  graphs.

It also runs the identity controls above.

| Platform | Result | Interpreted | Compiled |
|---|---|---|---|
| macOS ARM64 | 33/33 byte-identical | 903 s | 63 s |
| Linux aarch64 | 33/33 byte-identical | 795 s | 52 s |

## Platform qualification

- **macOS ARM64 (local, macOS 26.2):** build reproducibility, the differential and the identity controls (above).
- **Linux aarch64:** build reproducibility, the differential (33/33) and the identity controls (7/7).
- **Linux aarch64 (Ubuntu 24.04 container on this host, the official `lean-4.19.0-linux_aarch64` archive).**
  - The toolchain was installed root-owned in a fresh 0755 directory, as CI installs it. The archive's SHA-256,
    `f19136d56bc3a5dc9af21edc88e64256c192d3f42c3e872dbeb30e392d7ad206`, is recorded as observed: the repository
    pins only the x86_64 archive.
  - The model manager refuses the container's overlay root filesystem, so the toolchain, caches and work
    directories were on tmpfs, a qualified filesystem.
  - The native kernel needed by the witness cases was built with Clang 18 and `-rtlib=compiler-rt`, because its
    128-bit arithmetic needs Clang's builtins. CI's LLVM 22 provides them. GCC 13 rejects the kernel's
    (pre-existing) `__int128` under `-Werror=pedantic`; the project builds with Clang, as CI does.
- **Hosted Linux (x86_64, `ubuntu-24.04`):** not yet run. The hosted workflow runs on push, and pushing is not
  authorized until review.

**Compiler, linker and runtime differences recorded:**
- macOS links with Apple ld64 against the SDK's libc++ and libSystem.
- Linux links with the toolchain's `ld.lld` and glibc 2.39 (the container's).
- Both compile with the toolchain's clang through `leanc`. Both executables are statically linked against the same
  Lean runtime libraries, each from its own platform's toolchain archive.

## Performance

`on_body` invocation replay, CPU-bound, measured several times. The 60 s replay limit is unchanged.

| Platform | Interpreted | Compiled |
|---|---|---|
| macOS ARM64 | 40.3–41.6 s CPU (wall up to 51 s under load) | 2.71–2.72 s CPU, 2.73–2.75 s wall |
| Linux aarch64 | 39.9–41.0 s CPU, 40.1–41.2 s wall | 2.63–2.67 s CPU, 2.66–2.68 s wall |

The nested f, h and g replays and summaries match this profile: about 40.5 s interpreted and 2.72 s compiled on
macOS (`ci/evidence/m1.1-2026-12-17/performance/`). The 33-case differential corpus took 903 s interpreted and 63 s
compiled.

**Release (2026-12-18, the combined M1.1 and compiled-reference snapshot).** 119/119, run time 19,944 s.
- The compiled reference was built once inside the run (512 s) and pinned by its identity (`55cb31f1…`, executable
  `31dd5918…`); its post-run verification passed.
- Checks that replay through the route got faster: the nested chain 1,754 s to 1,114 s, dispatch-source 527 s to
  398 s, production dispatch 341 s to 246 s.
- The checks that compare the native kernel with Lean directly stay interpreted, by design, so no existing check
  changed. They dominate the total. With the new differential (959 s) and heavier machine load (a load average of 22
  to 33 against 10 to 24), total check time was 19,120 s, against 16,942 s for the last interpreted release.
- Reducing release time further would mean running those harness comparisons compiled as well, a change to existing
  checks that needs its own authorization, or restructuring qualification parallelism (deferred).
