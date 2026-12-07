# N4: standalone qualification of the native configured route

> **Since the activation after N4:** a successful result is `native_verified`, not `native_checked`, issued only when every required phase completed. See [native-verified.md](native-verified.md). This document records the milestone as qualified.

Status: **qualified, for review.**

- macOS arm64: qualified locally, release tier and standalone check.
- Linux x86-64: qualified in hosted run 47855451598 (job `standalone`, 82 of
  82). The hosted record is in [qualification.md](qualification.md).

- Results stay `native_checked`.
- `native_verified` is proposed, not active ([native-verified.md](native-verified.md)).
- No production inventory rule changes.

N4 adds no semantic capability. It demonstrates that the existing native route
works where neither Python nor Lean is installed. That route is `crust verify`
and `crust compose`, with N3's independent correspondence and the linked native
kernel.

## 1. Dependencies

| | Build time | Verification time |
|---|---|---|
| C++ compiler (pinned clang++ 22.1.8), CMake | yes | **no** |
| LLVM/Clang development headers and libraries | yes | **only** the shared libraries `crust` loads (below) |
| Python | yes (qualification tooling, references) | **no** |
| Lean | yes (references, formal checks) | **no** |
| External `clang` executable | no | **no** |
| The repository, the qualification infrastructure | yes | **no** |
| Network | build only (fetching pinned archives) | **no** |
| `crust` | — | yes |
| `libclang-cpp` | — | yes, identity-checked |
| macOS: `libLLVM.dylib`, and Homebrew's `libz3` and `libzstd`, which it links | — | yes (`libLLVM` identity-checked) |
| Linux: none beyond `libclang-cpp`; LLVM is linked into the executable | — | — |
| Clang builtin headers (`lib/clang/22/include`) | — | yes, identity-checked |
| C library headers (macOS SDK; Linux `libc6-dev`) | — | only for sources that include them; inputs, like the source |
| C++ runtime, libc, libz | — | yes (operating system) |

The package is the executable and the native libraries and builtin headers it
is bound to, at their configured absolute paths. The binary is not relocated:
the builtin-header path is fixed when it is built. N4 does not require static
linking or a single file.

## 2. Environments

**Linux (hosted job `standalone`, `platform/standalone-native-route`).**

- **Image:** `ubuntu:24.04` plus `libc6-dev` only, installed without recommended
  packages. The image holds only the package.
- **Run:**
  - `--network none`;
  - `--cap-drop ALL`;
  - a read-only root filesystem;
  - an unprivileged user (uid 10001);
  - every verification under `prlimit --nproc=0`, so no process can be created.
- **Assertions:**
  - inside the image, no `python3`, `python`, `lean`, `lake`, `clang`, `gcc`,
    `cc`, `c99` or `tcc`; no Python library directory; no repository;
  - no Python, Lean, Clang, GCC, C preprocessor or LLVM package installed.

**macOS (local).** A `sandbox-exec` profile per invocation:

- **Reads:** file contents may be read only from:
  - `/System`, `/usr/lib`, `/`, and `/dev/null`, `/dev/random`, `/dev/urandom`;
  - the bundle;
  - the executable's directory;
  - the builtin headers;
  - the linked libraries, by real path and by install name.
- **Writes:** only the bundle's scratch and output directories, and the route's
  per-user temporary directory.
- **Denied:** executing anything but `crust`, process creation, and the network.

A probe in the same profile shows Python, Lean, the repository and the
Python/Lean driver **unreadable**. A positive control reads a bundle file. On
macOS this is an access restriction, not an uninstalled system; the Linux
image is the clean environment.

## 3. Coverage and comparison

**The bundle** holds copies of the inputs, the contracts and each invocation's
arguments. It has the same absolute path inside and outside, so each
standalone receipt must equal the receipt of the same executable run outside,
apart from timings. Every verify case must also agree with the Python/Lean
route: `verified_with_trust` ↔ `native_checked`, `rejected` ↔ `rejected`,
`unsupported` ↔ `unsupported`.

| Invocations | |
|---|---|
| `verify` | 49 cases: the N2 route's 16 allocator-instance providers, 25 factories and 8 consumed-record providers, including contract substitutions, alignment controls and the descriptor validity controls `no_validity_check` and `validity_voided` |
| `compose` | 3 same-unit pairs, including one the composition binding refuses |
| `correspond` | 10 coordinated graph corruptions from the suites: refused, as outside |
| Infrastructure controls | missing contracts, malformed contracts, unreadable source, absent source, unknown function |
| Dependency controls | see below |

**How the checks add up (macOS: 84, since the isolation controls were added at `eda6f19`).**

| Group | Checks |
|---|---|
| `verify` invocations, each compared with the outside receipt and with the Python/Lean route | 49 |
| `compose` invocations | 3 |
| Correspondence corruptions (`crust correspond`) | 10 |
| Infrastructure controls | 5 |
| **Invocations (subtotal)** | **67** |
| Environment probe: Python, Lean, the repository and the driver unreadable | 4 |
| Positive control for the probe | 1 |
| Isolation controls: process creation, network and writes denied; a fork succeeding outside | 4 |
| Control setup: relinked copies load the corrupted library (re-signed and unsigned) | 2 |
| Dependency controls (below) | 6 |
| **Total** | **84** |

**On Linux the total is 82:**

- the same 67 invocations;
- the image build;
- five isolation controls: a fork denied under the limit and succeeding
  without it, loopback only, a read-only root, uid 10001 with no
  capabilities;
- the runner's completion;
- two environment checks: the in-image probe and the installed packages;
- six dependency controls: corrupted `libclang-cpp`, missing
  `libclang-cpp`, a modified builtin header, a missing builtin header, and
  both patched identity records.

**Dependency controls.** None may yield `native_checked`.

| Control | macOS result |
|---|---|
| Corrupted `libclang-cpp` (one byte), re-signed: loadable | `unsupported`, infrastructure: identity differs, `libclang-cpp` |
| Corrupted `libclang-cpp`, unsigned | `unsupported`, infrastructure: identity differs, `libclang-cpp` |
| Missing `libclang-cpp` (unreadable) | the loader refuses; no receipt |
| Missing builtin header | `unsupported`, infrastructure: the libraries or builtin headers cannot be read |
| Identity record patched: `libclang-cpp` | `unsupported`, infrastructure: identity differs, `libclang-cpp` |
| Identity record patched: LLVM | `unsupported`, infrastructure: identity differs, `libllvm` |

On Linux the corrupted, missing and modified libraries and headers are bind-mounted over the package's
paths in the image.

**Results, macOS arm64:**

| Build | Checks | Statuses (verify and compose) | Python/Lean agreement |
|---|---|---|---|
| Sanitizer-instrumented (qualification build), in the release regression | 80 of 80 passed | 21 `native_checked`, 22 `rejected`, 14 `unsupported` | every verify case |
| Release (`CMAKE_BUILD_TYPE=Release`, no sanitizer) | 80 of 80 passed | the same | every verify case |

Both runs include the two-sided corrupted-library controls.

## 4. Performance

Medians over the 21 `native_checked` invocations, in the standalone
environment (load average about 7.8):

| Phase (ms) | Release | Sanitizer |
|---|---|---|
| Configuration and contracts | 0.21 | 1.51 |
| Compiler identity: hashing `libclang-cpp`, `libLLVM` and the builtin headers (not optimized) | 262 | 600 |
| Token digest | 7.4 | 25.8 |
| Clang audit and lowering | 4.2 | 11.8 |
| Correspondence parse | 2.6 | 5.5 |
| Correspondence check | 3.8 | 28.5 |
| Kernel | 0.10 | 2.2 |
| Composition (compose only) | 0.23 | 8.0 |
| Receipt | 0.03 | 0.18 |
| **End to end** | **281** | **686** |

**Peak resident memory (Release):** median 68.8 MB inside the sandbox and
68.6 MB outside; maximum about 72 MB.

Compiler identity dominates at about 93% of the Release time. As directed, it
has not been optimized.

## 5. Not established by N4

- The trusted base is unchanged: Clang's front end and layout engine, the
  declared premises, and the correctness of the native kernel and
  correspondence, which are differentially qualified, not proved.
- `native_verified` is not active, and no production receipt changes class.
- On macOS, the environment restricts access to Python and Lean; it does not
  uninstall them.
