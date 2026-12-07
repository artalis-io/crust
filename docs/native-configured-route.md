# N2: native configured verification route

> **Since the activation after N4:** a successful result is `native_verified`, not `native_checked`, issued only when every required phase completed. See [native-verified.md](native-verified.md). This document records the milestone as qualified.

Status: **implemented and qualified locally (2026-12-06); not committed.**
Assessment: [native-configured-route-assessment.md](native-configured-route-assessment.md).

```text
crust verify  --function NAME --contracts FILE.json [-I DIR]... [-D DEF]... [--system DIR]...
              [--target TRIPLE] [--cflag FLAG]... SOURCE.c
crust compose --producer NAME --consumer NAME --contracts FILE.json [options] SOURCE.c
```

The native route verifies three kinds of configured function with the `crust`
executable alone:

- an allocator-instance provider (a `scalar_function` with descriptor
  formals);
- an exported-record construction (factory);
- a consumed-record provider.

It also composes a factory with a consumed-record provider in one translation
unit. It runs no Python, no Lean and no external compiler process.

## Evidence classification

| | Native route (N2) | Qualified route (`crust-contracts`) |
|---|---|---|
| Success status | `native_checked` | `verified_with_trust` |
| Counted as production evidence | **No.** No evidence inventory counts it. | Yes, per the existing policy |
| Independent source correspondence | **Not performed.** The receipt says `not independently checked (requires N3)`. | Performed (`allocator_correspondence`, `entry_premises`) |
| Lean replay | **Not performed** | Mandatory |
| Composition | Abstract, over the two lowered graphs. **Not source-bound** (requires N3). | Lean `compose-run` and the source binding |

`native_checked` is not equivalent to `verified_with_trust`.

**The gap is real.** On two factories the qualified route's correspondence
refuses the source, because no declared descriptor query dominates the
acquisition:

- natively, `no_validity_check` is `native_checked`;
- natively, `validity_voided` is rejected by the kernel.

These are the only verdict differences in the differential qualification. They
are enumerated explicitly, and they are the reason N3 is mandatory.

## What the route does

| Step | Implementation |
|---|---|
| **Environment** | Reduced to the qualified route's fixed one: `PATH=/usr/bin:/bin`, `LC_ALL=C`. No inherited compiler variable (`CPATH`, `SDKROOT`, configuration files) reaches the compiler. |
| **Configuration** | A port of the qualified flag whitelist (`configuration_flags`): the native target only, `-f[un]signed-char` and arm64 `-mcpu`, a restricted `-D` grammar, and `CR_`/`CRUST_` reserved |
| **Contracts** | A 64 KiB limit. Rows are normalised by a C++ port of `function_effects.normalize`, and the result is compared with Python's on every fixture. Non-integer numbers are refused. Only the three N2 effects are admitted for the selected functions; any other effect is refused as outside the route. |
| **Compiler** | The linked Clang, in process, with the qualified profile flags (`--no-default-config -std=c11 -nostdinc -fno-modules -pedantic-errors -Werror`, the configured options, `-Wno-gnu-zero-variadic-macro-arguments`). Search order: `-I` the configured directories, then `-isystem` the builtin headers and the configured system directories. |
| **Dependencies** | A file system that snapshots each file on first read admits only the source and `.h`, `.inc` and `.def` files under the configured roots. Each file is read once, hashed, and served from memory to every compilation. |
| **Token digest** | In-process preprocessing (`-E -P`) with and without `CRUST_ANALYSIS`. The outputs must be identical. |
| **Admission and lowering** | The audit plugin's `Audit` consumer (`src/admission/audit_consumer.hpp`), run in process with the plugin's options. Configured lowering is the one shared function `lowerConfigured`. Its only other caller is the plugin. |
| **Kernel** | The serialized graph is re-read (`parse`), checked for instruction forms and verified by the linked kernel, as the qualified route checks it with `crust-ir` |
| **Composition** | `crust::compose` (N1) on the two lowered graphs. Each function is bound against its own contract rows. |
| **Receipt** | Status, the assurance statements, compiler identity, profile, source and dependency digests, the contract and normalised-contract digests, the token digest, the graph and its SHA-256, trusted premises, guarantees, and timings by phase |

## Compiler identity

The in-process compiler's identity is established at every run. **It must
equal the identity recorded when the executable was built**, or the run is
refused with `failure: infrastructure`.

| Component | Established from |
|---|---|
| Clang and LLVM versions | `getClangFullVersion()` at run time, which must be 22.1.8 and agree with the version the build was configured with |
| Linked libraries | The paths of the loaded `libclang-cpp` and `libLLVM` (`dladdr`) and their SHA-256 hashes. Both must equal the hashes recorded at build time. |
| Builtin headers | The SHA-256 of the sorted listing of every file and its digest under the resource `include` directory. It must equal the build-time digest. |
| Target | The effective triple, computed by the driver as `-print-effective-triple` computes it, and the compiled triple |
| Build provenance | The compiler that built `crust`, and the `LLVM_DIR` it was configured with |
| Effective configuration | The full flag list, include and system directories, and the environment |

The qualified route instead pins the external `clang` 22.1.8 driver binary. On
this machine that binary loads the same `libclang-cpp`. The native route does
not use that driver binary or its hash.

## Explicit receipt differences

These are the receipt differences from the qualified route. All of them follow
from the intentionally different assurance level, and the differential harness
checks every other field:

- **Status:** `native_checked` versus `verified_with_trust`.
- **Assurance statements:** `source_correspondence` and `lean_replay` record
  that neither was performed; `witness` is absent.
- **Consumed-record premises:** recorded as the raw lowering premises. The
  qualified route renders them as E1–E7 text after its independent
  `entry_premises` check. The raw lines are compared with the qualified
  route's lowering trust lines.
- **Compiler identity:** recorded as above, instead of the driver hash and the
  header-namespace digest.
- **Out-of-scope contracts:** a contract outside N2 (typed memory, inspection,
  standalone) is refused before compilation.

## Not in N2

- Independent source correspondence, and the source-bound composition binding
  (N3).
- The typed-memory, inspection and standalone routes.
- Local-call, provider-certificate and arithmetic replays.
- Standalone qualification with no Python or Lean installed (N4). The
  isolation check here is preliminary.
