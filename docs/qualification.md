# Qualification inventory and Linux baseline

## Canonical inventory

[`ci/qualification.py`](../ci/qualification.py) is the single list of mandatory
checks. Hosted CI ([`.github/workflows/verify.yml`](../.github/workflows/verify.yml))
and frozen qualification both run their checks from it; neither keeps its own
list of commands. `python3 ci/qualification.py --list` prints the inventory.

Each check has a **tier**:

| Tier | Meaning | Examples |
|---|---|---|
| `self-contained` | This repository and pinned toolchains only (LLVM 22.1.8, Lean 4.19.0) | static inventories, kernel CTest, frontend separation, self-contained CTest cases, formal modules, the 21 differential suites, typed memory, function effects, mutable receiver, owned children (F3 provider certificates and composed callers) |
| `external` | A pinned external production interface | Keel-dependent CTest cases; allocator Stage A (Keel `KlAllocator`) and Stage B (bitnet.c `BnAllocator`) |
| `platform` | A platform-specific property | Apple-only CTest cases; the model-cache security test (qualified on macOS/APFS and Linux/ext4) |
| `release` | Every tier, run inside `src/contracts/lean_model.py release` (fresh pinned model cache) | frozen release qualification |

**Production evidence classes.** Production checks carry an evidence class,
reported separately by the runner:

| Class | Meaning | Checks |
|---|---|---|
| `production-function` | One unmodified production function, verified by the general pipeline with Lean replay | Keel `stdlib_free`, OTTO `trace_destructor`, bitnet.c `bn_platform_aligned_free` (group `production`; macOS SDK configuration) |
| `production-interface-caller` | A caller written against a real production interface | allocator Stages A (Keel) and B (bitnet.c) |
| `production-lifecycle` | A complete production component lifecycle | none yet |

The three production function checks replay the committed receipts in
`tests/ownership_adoption/` through `tests/ownership_adoption/production_functions.py`.
They require the judgment to be identical: status, Lean verdict, graph digest,
ownership, effects, requirements, operands, lowering and contract digest.
They need the pinned public checkout of OTTO (`--otto`,
`ad177d22752cb8f30dc4666496984e4056c52397`) in addition to Keel and bitnet.c.
They are qualified only under the recorded macOS configuration, are blocked on
other platforms, and are not in the hosted Linux jobs. Historical specialized
receipts (`src/production/`) are not general-pipeline evidence and are not in
these classes.

Each check also has a **group** (the CI job that runs it), its **needs**
(`llvm`, `lean`, `build`, `keel`, `bitnet`, ...) and, for platform checks,
the **platforms** on which the property is qualified.

A selected check whose needs are missing, or whose platform is not
qualified, is reported **blocked**, never passed. The runner exits with
status 0 only when every selected check passed, 1 when any failed, and 2
when none failed but some were blocked.

External repositories are public and pinned by exact revision. Hosted CI
checks them out read-only with `persist-credentials: false`. A checkout at
any other revision counts as unavailable and blocks the dependent checks.

| Repository | Revision |
|---|---|
| `artalis-io/keel` | `10fad338355998829987d9dd51244799fd4ef087` |
| `artalis-io/bitnet.c` | `ab9e8e8661371ee33fb086980b675aae88246de5` |
| `artalis-io/otto` | `ad177d22752cb8f30dc4666496984e4056c52397` |

**CTest classification.** CTest's test set depends on configuration and
platform. [`ci/ctest-classes.json`](../ci/ctest-classes.json) lists the
cases that are not self-contained:

| Class | Count | Condition |
|---|---|---|
| Keel-dependent | 29 | defined only when configured with `CRUST_KEEL_SOURCE` |
| Apple-only | 16 | defined only on Apple platforms |

On macOS with Keel, the 123 CTest cases split into 78 self-contained, 29
Keel-dependent and 16 Apple-only. The check `frontend/ctest-classification`
fails if any configured case is unclassified, or if a class does not match
the configuration and platform. Adding a test therefore requires
classifying it.

**Frozen release qualification.** Run the canonical inventory on an
immutable snapshot inside a fresh pinned cache:

```
python3 src/contracts/lean_model.py --lean LEAN --module ResourceCFG --module Temporal \
  release --record release.json -- \
  python3 ci/qualification.py --tier release --lean LEAN --llvm LLVM --build BUILD \
  --keel KEEL --bitnet BITNET --report report.json
```

## Recorded qualification coverage gap

The frozen qualifications behind commits `53e3ea1`, `1221d40`, `bef9e29`,
`a22e5a7` and `4c50941` did not run `ci/general_boundary.py` or
`ci/arithmetic_inventory.py`. Those checks were in hosted CI only, and the
frozen scripts kept their own command lists. Their recorded evidence is
unchanged and remains accurate for the checks it lists, but it does not
cover these two checks. The canonical inventory now includes both.

## Inventory defect introduced by `1221d40`

`ci/arithmetic_inventory.py` fails from commit `1221d40` onwards. This is a
**qualification defect** in that commit. It has two layers:

1. A comment placed inside the `Op` enumerator list contains a comma, so the
   inventory parser read comment text as an enumerator. The comment has been
   moved above the enum, with no change to any enumerator, value or order (all
   42 enumerators verified identical) and no change to execution.
2. That parse error was hiding the real gap. The four operations added by
   `1221d40` (`AllocatorCopy`, `AllocatorRequire`, `AllocatorInvalidate`,
   `ReleaseSized`) and five wire directives (`allocator_instance`,
   `allocator_copy`, `allocator_require`, `allocator_invalidate`,
   `release_sized`) have **no numerical classification** in
   [`arithmetic-consumers.md`](arithmetic-consumers.md).

**Status: resolved** (after approval). The classifications were confirmed
against the kernel and Lean transitions:

- `release_sized` is *invocation replay*:
  - **Executed operands:** two executed `define_int` definitions, the size
    and the base displacement.
  - **Frontend:** admits only positive literal sizes of at most 31 value bits
    (a value-preserving implicit conversion), and literal displacements on a
    `char *` or `unsigned char *` cast of a tracked base.
  - **Kernel and Lean:** the size must be non-negative and equal to the
    captured extent, and the displacement zero.
  - **Lean additionally:** `CInt.fits`, `size_bits` 32 or 64, and an extent
    below `2^size_bits`.
  - **Descriptor:** compared by slot identity.
- `allocator_copy`, `allocator_require`, `allocator_invalidate` and
  `allocator_instance` are *independent*: their operands are slot indices,
  numerically represented resource identities, not C integer values.

Graph-arithmetic recording and the ownership-only worklist refuse all four
operations. `ci/arithmetic_inventory.py` and `ci/general_boundary.py` now
pass on macOS and Linux. The coverage-gap disclosure above remains.

## Linux baseline (`main` at `a4679ff`)

Every hosted run of `main` since `1d21724` failed. These causes were
established by reproducing the hosted configuration on x86-64 Ubuntu 24.04
with the pinned LLVM 22.1.8 release archive (SHA-256 `df0e1ecf…`).

### `frontend`: link failure

The failure is:

```
undefined reference to `typeinfo for llvm::ErrorInfoBase'
undefined reference to `typeinfo for llvm::support::detail::format_adapter'
```

It occurs in `frontend.cpp.o`, linking the `crust` executable. Established
facts:

| Fact | Evidence |
|---|---|
| The pinned Linux LLVM is built with `LLVM_ENABLE_RTTI OFF`, `LLVM_ENABLE_EH OFF`, `LLVM_ENABLE_PLUGINS ON` and `CLANG_LINK_CLANG_DYLIB OFF`; there is no `LLVM` dylib target | `lib/cmake/llvm/LLVMConfig.cmake`, `lib/cmake/clang/ClangConfig.cmake` |
| `crust` links the static `libLLVMSupport.a`, `libLLVMOption.a` and `libLLVMDemangle.a`, and the shared `libclang-cpp.so.22.1` | verbose link command |
| `frontend.cpp` is compiled without `-fno-rtti` (RTTI on) | verbose compile command |
| The expected providers (`libLLVMSupport.a` defines `ErrorInfoBase`'s vtable) contain neither typeinfo symbol, and neither does `libclang-cpp.so` | `llvm-nm` |
| The failure is the same without sanitizers, so it is not the UBSan `vptr` check | experiment E1 |
| macOS Homebrew LLVM 22.1.8 (used for all local qualification) has `LLVM_ENABLE_RTTI ON` and links the LLVM dylib, so the typeinfo exists | `LLVMConfig.cmake` |

**Cause:** an RTTI mismatch. Objects compiled with RTTI instantiate LLVM's
polymorphic templates (`ErrorInfo<ErrorList, ErrorInfoBase>`,
`provider_format_adapter<json::Value>`) and refer to base-class typeinfo that
an RTTI-disabled LLVM does not define.

**Repair:** in `cmake/LLVMRuntime.cmake`, the targets compiled against LLVM
(`crust`, `crust-admission-audit`, `crust-production-audit`) get
`-fno-rtti` when the imported LLVM reports `LLVM_ENABLE_RTTI OFF`. No source
uses `dynamic_cast`, `typeid` or exceptions.

### `frontend`: CTest crashes hidden behind the link failure

Once `crust` linked, 24 of the 65 `separation.py` CTest cases failed. Clang
aborted with `munmap_chunk(): invalid pointer` whenever it loaded the
admission plugin; a trivial `int main(void){return 0;}` reproduced it.

**Cause:** the pinned Linux `clang` links LLVM and Clang statically and
exports 63,523 symbols for plugins. The plugin modules linked
`libclang-cpp.so` and the static LLVM libraries, which loaded a second copy
of Clang and LLVM global state into the same process. macOS Homebrew `clang`
links `libclang-cpp.dylib` and `libLLVM.dylib`, so a plugin linking the same
libraries shares a single copy.

**Repair:** `crust_clang_plugin_libraries` links the shared libraries when
`CLANG_LINK_CLANG_DYLIB` is ON (unchanged behaviour). Otherwise, when
`LLVM_ENABLE_PLUGINS` is ON, it links nothing and resolves symbols against
the host `clang`; otherwise configuration fails explicitly.

**Results on Linux with both repairs:**

| Check | Result |
|---|---|
| `separation.py` | 65/65 CTest cases pass |
| Production configuration | 73/73 pass |

**macOS:** with the qualified Homebrew LLVM, the generated compile flags and
link commands of all three targets are identical before and after the
repairs.

### `formal`: timeout

At `a4679ff` only, `resource_mutation` hit its 120-second subprocess timeout
while running `lean --run formal/lean/ResourceCFG.lean decisions …`, which
re-elaborates the whole model. The earlier commits passed this job, so this
is an infrastructure timeout near its limit, not a semantic failure.
`bef9e29` (the shared compiled model) removed the re-elaboration, and the
hosted `formal` job passed at `a22e5a7`.

### `formal` at `4c50941`: toolchain symlink permissions

The hardened model cache refused the official `lean-4.19.0-linux` toolchain,
naming `lib/libLLVM-15.0.1.so`. That file is a **symlink**. On Linux, symlink
mode bits are always `0777`, are never used for access control, and cannot be
changed. The cache's toolchain walk applied the "not writable by others"
test to symlinks too; on macOS, symlink modes are `0755`, so this never
showed there. The pristine archive has no group- or other-writable files or
directories, only 12 symlinks.

(An earlier version of this record said the archive shipped writable files
and added a `chmod -R go-w` step to the workflow. That diagnosis was wrong
and the step has been removed.)

**Repair** (with the Linux cache portability): for a symlink, the toolchain
walk requires a trusted owner and a target inside the toolchain, but no mode
test. Replacing a symlink requires writing its directory, and the walk checks
directories.

### Allocator Stages A and B: LeakSanitizer

On Linux, Stage A (`cross_context`) and Stage B (`changed_context`) first
failed: the native fixture printed nothing. AddressSanitizer enables
LeakSanitizer by default on Linux but not on macOS. These fixtures
deliberately leak (they release through the wrong instance), so LeakSanitizer
ended the process at exit and the harness's buffered report was never
flushed.

The harness's own tracking allocators are the qualified leak detector: they
flag "allocation outstanding at exit".

The first repair disabled LeakSanitizer for every native run. It now applies
only to the 11 fixtures marked `deliberate_leak` in the suite files: Keel's
`cross_context`, `wrong_instance`, `changed_context`, `aliased_write`,
`wrong_size`, `interior`, `stale_lifetime`, `failure_leak` and
`result_binding`, and bitnet.c's `bn_changed_context` and `bn_wrong_size`.
These were identified empirically on Linux with LeakSanitizer on: exactly
these leak, by design.

Accept fixtures always run with leak detection, and the runner refuses a
`deliberate_leak` mark on one. No verdict or harness logic changed.
After the repair, all 16 fixtures' judgments on Linux (driver, kernel, Lean,
native verdict and violation kinds, correspondence mutations) are identical to
the committed macOS records, under the same model digest.

### Linux qualification through the canonical inventory

This was run on x86-64 Ubuntu 24.04 under Rosetta (Apple `container`), with
the pinned LLVM and Lean and with Keel and bitnet.c at their pinned
revisions. It mirrors the hosted jobs
([evidence](../ci/evidence/linux-baseline/)).

| Group | Result |
|---|---|
| static | `general-boundary` passed; `arithmetic-inventory` **failed** (the open classification defect) |
| kernel | CTest passed |
| frontend | separation passed (65/65); CTest passed: 78 self-contained and 12 Keel cases. The first run's classification failure exposed a third class of 17 Keel-and-Apple cases, now in `ci/ctest-classes.json`; with it, classification passes on Linux (90 = 78 + 12) and macOS (123 = 78 + 12 + 17 + 16) |
| formal | all 10 formal modules, local calls, all 21 differential suites (including `resource_mutation`), kernel conditional: passed |
| contracts | typed memory, function effects, mutable receiver, owned children (F3): passed |
| external | allocator Stage A (Keel) and Stage B (bitnet.c): passed after the LeakSanitizer repair |
| platform | Apple-only CTest classes: **blocked** on Linux. The model-cache security test was blocked in this root run; after the Linux cache portability it passes as an unprivileged user (see below) |

This run executed as root inside the container. Hosted runners use an
unprivileged account, so the cache's ownership checks are exercised
differently there.

### macOS no-regression through the canonical inventory

The release tier ran on an immutable snapshot of `4c50941` plus these
repairs, inside `lean_model.py release`
([evidence](../ci/evidence/macos-baseline/); manifest unchanged before and
after).

- **Totals:** 47 passed, 2 failed, 0 blocked.
- **Self-contained, external and platform tiers:** all passed, including all
  123 CTest cases (78 + 12 + 17 + 16), every differential suite, the contract
  qualifications, Stages A and B, the Apple-only classes and the model-cache
  security test.
- **Receipts:** all 10 receipt and qualification files are identical to
  `4c50941`'s frozen run after normalizing paths and the additive
  `lean_model` records.
- **Release run:** 2 model builds; post-run verification passed.

The two failures:

- `static/arithmetic-inventory`: the open classification defect.
- `kernel/ctest`: in the kernel-only configuration the runner set only the
  C++ compiler, so C was built with Apple's Command Line Tools `cc`. An
  AddressSanitizer binary from that compiler stalls right after initializing
  its interceptors, so the trivial `annotation-erasure` program never ran.
  This configuration had never run on macOS. The runner now takes `--cc` and
  sets both compilers. With the qualified Homebrew LLVM 22.1.8 `clang`, the
  check passes (17/17).

## Linux cache portability

The model cache now has Linux equivalents of every macOS security mechanism
(see [lean-model-cache.md](lean-model-cache.md)):

- **Filesystem and ACLs:** a filesystem allowlist (ext4, XFS, Btrfs, tmpfs),
  then ACL classification as absent, extended, unreadable or unsupported.
  Only an absent ACL is accepted.
- **Atomic rebuild:** a descriptor-relative `renameat2(RENAME_EXCHANGE)`,
  with no non-atomic fallback.
- **Private copies:** byte copies through validated descriptors, with a
  device and inode check on the copy.
- **Toolchain symlinks:** checked for owner and target only.
- **Root creation:** under umask `077`.

The adversarial cache test runs platform-appropriate mechanisms:

| Platform | Checks |
|---|---|
| macOS | 115 |
| Linux, as an unprivileged user (uid 2000, umask 002), on ext4 | 128 |

An independent review found no blocking issue for other local users. Its
should-fix findings were resolved and confirmed:
- the filesystem gate, and treating unknown `system.*` attributes as ACLs;
- private root creation under any umask;
- decisive tests of the descriptor-based ACL path;
- a test of the clone identity check;
- the sealed entry after a failed exchange.

**Hosts outside the allowlist are refused.** Hosts whose cache, scratch,
toolchain or any ancestor directory lies on another filesystem are refused
by design. Examples: an overlay root (Docker), root-on-ZFS, ecryptfs, or
squashfs/snap toolchains. Hosted `ubuntu-24.04` runners use ext4.

The Linux baseline evidence script
([`ci/evidence/linux-baseline/run.sh`](../ci/evidence/linux-baseline/run.sh))
predates the filesystem gate. It placed the cache and toolchain on the
container's virtiofs mount, which the cache now refuses. Rerun it with the
cache and toolchain on ext4, as the portability qualification did.

## Cross-platform qualification

Both platforms ran the canonical inventory
([evidence](../ci/evidence/cross-platform/)):

| Platform | Commit | Result |
|---|---|---|
| Hosted Linux (GitHub Actions run 47167783348, `ubuntu-24.04` x86-64, unprivileged `runner` user) | `deab45e` | All jobs passed. static 2/2; kernel 1/1 (CTest 17/17); frontend 4/4 (separation 70/70, classification 90 = 78 + 12, self-contained CTest 78/78, Keel CTest 12/12); formal and contracts 39/39 (10 formal modules, local calls, 21 differential suites including `resource_mutation`, kernel conditional, typed memory, function effects, mutable receiver, owned children (F3), Stages A and B); cache security 128 checks. Blocked: the two Apple-only CTest classes. |
| macOS/APFS frozen release (snapshot of `66bee8f`, inside `lean_model.py release`) | `66bee8f` | 49/49 passed, 0 blocked, including all 123 CTest cases and the cache security test (114 checks; the snapshot has no Git metadata, so the Git-only check is skipped). 2 model builds; post-run verification passed; manifest unchanged. |

`deab45e` differs from `66bee8f` only in `.github/workflows/verify.yml`.

**Identical semantic judgments.** 47 checks ran on both platforms. 45 have
identical verdict output, including every differential suite's results and
all 16 Stage A/B fixture judgments. The other two differ only in
platform-specific counts: the CTest classification totals, and the number of
cache security checks. The only checks run on just one platform are the two
Apple-only CTest classes (macOS).

**Hosted runner image.** The runner image sets an inheritable default ACL on
`/home` (granting the `runner` user `rwx` on new children) and makes `/opt`
world-writable without the sticky bit. The cache refused a toolchain beneath
either, as designed; the first two hosted attempts reported every
Lean-dependent check blocked. The workflow therefore installs the pinned
toolchain root-owned in `/crust-toolchain` (mode `755`, directly under `/`)
and keeps the cache in a private directory under the sticky `/tmp`. The cache
policy was not changed.

## Remaining blockers

None for this milestone. Limitations that remain:

- The cache refuses hosts whose cache, scratch, toolchain or any ancestor
  directory is on an unqualified filesystem, or carries an extended ACL.
- Same-account and compromised-host threats are detected only by
  reproduction elsewhere.

## Derived alignment and Keel production integration (2026-12-08)

These are two separately reviewable changes.

**1. The schema extension** ([derived-alignment.md](derived-alignment.md)).
An `allocator_acquire` alignment may be derived from a public compile-time
configuration constant.

- **Binding:** in both routes, before lowering, from the configured snapshot,
  by two mechanisms that must agree. The unit's own macro table is one; a
  constant-expression probe compiled over the same snapshot is the other.
- **Validation:** the target, the configuration header's identity as an
  actual dependency, and validity.
- **Receipt:** the provenance is recorded. Refusal never falls back to a
  number.
- **Correspondence:** both checkers independently check the binding against
  the unit.
- **`contracts/derived-alignment`:** 22 checks, all passed. Both routes agree
  on every control. The coordinated corruptions give identical
  correspondence traces.

**2. Keel production integration** ([production/keel-alignment-binding.md](production/keel-alignment-binding.md) §9).

- **`platform/production-keel-alignment`:** 21 checks, all passed. It runs
  at the new pin `keel-alignment` = `e987b54d`; the general Keel pin is
  unchanged.
- **Both functions, both routes:** `buf_destroy` and the factory each verify
  as `verified_with_trust` with Lean replay accepted, and as
  `native_verified`, under the published contract. The factory's alignment is
  bound from `KL_ALLOC_ALIGNMENT` = 8 in Keel's configured header.
- **Composition:** Lean `compose-run` accepts, and the native composition
  agrees at every exit. The source-bound composition is `native_verified`,
  with a binding equal to the reference's.
- **Hypothetical removed:** the hypothetical alignment premise is removed
  from the factory assessment, which now checks only that the factory is
  refused at the general pin.

**Release tier on arm64 macOS:** 83 passed, 0 failed, 0 blocked, in 7,226 s.

- The snapshot equals the working tree.
- All 64 receipts' compared fields are unchanged. The factory assessment's
  result no longer has its hypothetical `conditional` section.

Committed as `95ea30d` (set A, the schema extension) and `6c9053b` (set B,
the Keel integration). Each matches the regressed snapshot. Set A was built
and its check passed on its own.

### Hosted qualification (2026-12-08)

**Qualifying run:** GitHub Actions run **47999145040**. All five jobs passed.

- Commit `dd5c47c`, tree `3176486cbd851f02d074123a6a4524b047d86767`.
- `dd5c47c` descends from the activation `ce20f0f`, set A `95ea30d` and set B
  `6c9053b`.

| Job | Result |
|---|---|
| static | 2 passed |
| kernel | CTest 17/17; 1 passed |
| frontend | separation 70/70; CTest 78/78 and 12/12; 4 passed. Platform tier: 2 Apple-only checks blocked |
| formal and contracts | **65 passed, 0 failed, 0 blocked**, including `contracts/native-verified-activation` (49) and `contracts/derived-alignment` (22); platform security 1 passed |
| standalone | `platform/standalone-native-route`: **82/82**. 21 `native_verified` receipts, in image `sha256:306216537a05…` built from `ubuntu:24.04@sha256:168a88cc…c7c391` (pinned by digest). Executable `6cf29fc9…`. |

**Archive digests.** Both the LLVM and Lean archives were verified in each job
that installs them. The Lean digest is fixed at first observation, not
publisher-authenticated.

**The activation commit `ce20f0f` itself has no hosted qualification.** Its
two runs (47901032094, 47929802695) never started, because of the Actions
outage. Its implementation was qualified as part of the descendant revision
`dd5c47c` above.

**One fix, test-only, before the qualifying run.** Run 47994570246 at
`6c9053b` failed one derived-alignment control on Linux. The control's
"incorrect" target was `x86_64-unknown-linux-gnu`, the runner's own triple.
`dd5c47c` names a triple that differs on every platform. The binding is
unchanged.

**Not run on hosted Linux: the production checks.** They are Darwin-only,
because their receipts are recorded against the macOS SDK and configuration:
`platform/production-keel-alignment`, the production-function receipts and
`platform/native-correspondence-interfaces`. Hosted Linux qualifies the
verification machinery, **not** the Darwin production receipts.

### M1 borrowed-receiver providers: hosted qualification (2026-12-08)

`8f11583` (signed commits `b2724cf`, `07029b9`, `8f11583` on `99b0e1f`; tree
identical to the locally qualified snapshot: local release tier **86 passed,
0 failed, 0 blocked**). Hosted run **48096856698: success.**

| Job | Result |
|---|---|
| static | 2 passed, including `static/arithmetic-inventory` (99 wire directives) |
| kernel | CTest 17/17; 1 passed |
| frontend | separation 70/70; CTest 78/78 and 12/12; 4 passed. Platform tier: the same 2 Apple-only checks blocked, by design |
| formal and contracts | **67 passed, 0 failed, 0 blocked**, including `contracts/borrowed-receivers-graphs` and `contracts/borrowed-receivers` (new); platform security 1 passed |
| standalone | `platform/standalone-native-route`: **82/82**, 21 `native_verified` receipts, image `sha256:fdee5fe4e3ef…` from `ubuntu:24.04@sha256:168a88cc…c7c391`; executable `d4d38d13…` |

`platform/production-keel-borrowed` is Darwin-only, like the other production
checks, and passed in the local release tier (macOS arm64).

### Production evidence inventory: admitted (2026-12-08, after M1)

Authorized after the hosted qualification above. Existing receipts keep their
historical provenance, and none is reclassified.

**Platform scope.** Every production-function receipt below is **macOS
arm64** (Clang 22.1.8, SDK headers), recorded and re-checked only by the
Darwin production checks. Hosted Linux qualifies the **verification
machinery** (engines, lowering, correspondence, Lean model, synthetic
qualification and the standalone native route), **not** these receipts.

| Kind | Count | Receipts |
|---|---|---|
| Production-function receipts | **8** | Keel `stdlib_free`, Keel `buf_destroy`, bitnet.c `bn_platform_aligned_free` and OTTO `trace_destructor` at their recorded pins (Keel `10fad33`); Keel `kl_http_body_reader_buffer` at `e987b54d` under the published alignment contract (`darwin-libsystem`, `KL_ALLOC_ALIGNMENT` = 8); Keel **`buf_on_complete`** and **`buf_on_error`** at `e987b54d` as **shared borrowed-receiver providers**, `verified_with_trust` (Lean replay accepted) and `native_verified`. The exclusive-contract variants are controls, not counted. Keel **`buf_on_data`** at `ee63966` (M5) as an **exclusive borrowed-receiver provider**, the complete unmodified function, `verified_with_trust` (Lean replay accepted) and `native_verified`. Its trusted caller premises are explicit (`kl_realloc` R1–R5 as published allocator obligations; the byte source's region, initialization, lifetime, non-overlap and non-interference; the entry premises E1–E10), and its exit guarantees (`len <= cap`, `max_size > 0 => len <= max_size`, the initialized prefix) are mechanically established; receipt `keel/borrowed/ee63966dcffc/buf_on_data.receipt.json`. The runner's per-check count is unchanged, because the receipt is produced inside `platform/production-keel-borrowed`. |
| Verified buffer-reader providers | **5** | `buf_destroy`, the factory, `buf_on_complete`, `buf_on_error`, `buf_on_data` (M5) |
| Buffer-reader obligations discharged | **14 of 19** | X1–X3, F2–F6 and D1–D6 (`buf_on_data`, M5; D5 under explicit trusted caller premises), each under its applicable premises. F1 and F7 are partial and uncounted; C1–C3 are open. Corrected after L1 from "8 of 19", which predated M5's D1–D6. |
| Source-bound production compositions | **1** | Factory to `buf_destroy`, under explicit trusted premises (transport and consumer re-run). |
| Source-bound contract-closure edges (L1) | **9** | Abstract contract closure ([contract-closure.md](contract-closure.md)); not actual production calls |
| Inductive contract closures (L1) | **1** | `append_closure` |
| Verified actual C call sequences | 0 | |
| Verified dispatch sites | 0 | |
| Complete production lifecycles | 0 | |

The two borrowed-receiver receipts rest on explicit premises: the entry
alignment 8 (E1, an entry precondition, not an allocator guarantee), receiver
identity (E2, that `self` is the base of a live `KlHttpBufReader`, assumed),
the shared loan (E3), E4–E7, the allocator interface rows, and no external
interference with tracked allocations
([borrowed-receivers.md](borrowed-receivers.md) §7).

Previous inventory (admitted after `99b0e1f`): 5 receipts, 2 providers,
8 of 19, 1 composition, 0, 0, 0.

What the composition establishes, and what stays assumed, is set out in
[production/buffer-reader-lifecycle-assessment.md](production/buffer-reader-lifecycle-assessment.md) §3.

## L1 contract closure (2026-12-12, for review)

[contract-closure.md](contract-closure.md). This adds evidence of a distinct
kind. It changes no count in the table above.

| Kind | Count |
|---|---|
| Source-bound abstract contract closures | **9 edges**, all `native_verified`. Each has a reference binding equal to the native one, and a Lean `closure-exits` report identical to the native report. |
| Inductive contract closure | **1** (`append_closure`, Lean) |
| Verified synthetic drivers | 0 |
| Verified direct C call sequences, indirect dispatch, complete lifecycles | 0, 0, 0 (unchanged) |

New checks:

- `contracts/contract-closure-graphs` (self-contained, 20 cases).
- `platform/production-keel-closure` (Darwin, evidence class
  `production-composition`; receipt
  `tests/ownership_adoption/keel/closure/ee63966dcffc/closure.receipt.json`).

**Qualification record.**

- Focused composition qualification: **12/12**. The checks were the closure,
  composition, native correspondence and native route checks, and
  `platform/production-keel-{closure,alignment,borrowed}`.
- **Release-tier run 1: 106/107, failed.** `platform/lean-model-cache-security`
  stopped with `StopIteration`. The run was given a partial copy of Lean 4.19.0
  (`/private/tmp/crust-lean-419`, the same version and commit) that has none of
  the toolchain's Lake `.olean` files, which that check hashes. All other 106
  checks passed. The toolchain path was an error in the run's invocation; L1
  was not involved.
- **Release-tier run 2: 107/107.** Same snapshot (identical manifest), the
  installed toolchain, and fresh pinned clones, clean before and after. The
  build succeeded. Production-function: 6 passed.

**Inventory correction (authorized at L1 acceptance).** The current table
above read "8 of 19" buffer-reader obligations discharged, which predated
M5's D1–D6. It now reads 14 of 19. The historical milestone records below it
are unchanged. L1 changes no obligation's status.

## Production inventory after completion and error dispatch (2026-12-15)

[production/l3-completion-results.md](production/l3-completion-results.md). This records the milestone's sites;
the obligation counts are unchanged.

| Kind | Count |
|---|---|
| **Conditionally verified production dispatch sites** | **3**: `on_body` (http1_parser_llhttp.c:157–167, L3d), `conn_body_error` (http_connection.c:553–557, S4) and `conn_body_complete` (:597–611, S2), at Keel `ee63966`. Each is verified by both routes under explicit premises: access paths (P), identity (I1), non-interference (N1), temporal authority (T1), permission (E3), interface and provenance (E11, E12), member-write writability and separation (W0, S4 and S2), and S2's imported read-only contract C0 for `kl_http_conn_resumed_this_iteration`, which is trusted and whose implementation is not verified |
| Buffer-reader obligations discharged | **14 of 19** (unchanged). F1 and F7 are partial (F7: three sites under premises; not promoted); C1–C3 are open |
| Verified buffer-reader providers | **5** (unchanged) |
| Source-bound contract-closure edges (L1) | **9** (unchanged) |
| Inductive contract closures (L1) | **1** (unchanged) |
| Complete production lifecycles | **0** |

**Not promoted.** No imported premise is promoted by this record: C0 stays a trusted premise, and the W0, P, N1 and
T1 rows stay premises. S1 (`kl_http_request_body_complete`) is not verified (stopped; see the results document
§7), and S3 and S5 are deferred.

**Qualification.** One complete immutable release-tier run passed **114/114**, with artifacts and sources
unchanged after qualification (`ci/evidence/l3-completion-2026-12-15/`). The new checks are
`platform/production-keel-body-error` and `platform/production-keel-body-complete`.

### Check 115: `platform/e2-correspondence` (2026-12-15, after acceptance)

- **What it is.** The E2 closure review's independent correspondence probe is registered as a permanent check, so
  the release inventory is now **115**.
- **What it checks.** Both correspondence checkers, each run without the lowering, get the accepted graph of the E2
  caller and 13 line-preserving variants. 2 are accepted and 12 refused with the recorded reasons; traces are
  identical in all 14.
- **How it was qualified.** On its own, not by a new release run:
  - the standalone run: 14/14;
  - the run through `ci/qualification.py`: 1 passed, 0 failed, with sources unchanged;
  - a negative control: an altered expectation fails (13/14).
- **What the release covers.** The complete release-tier run remains the **114/114** run above, which predates this
  check.
- **Records:** `ci/evidence/l3-completion-2026-12-15/check-115/`.

### M1 direct modular contract application (2026-12-16, returned for review)

- **New checks.** Two checks are registered, so the release inventory is now **117**:
  - `platform/direct-calls`: leaf direct callees, both routes, 26 checks;
  - `platform/direct-calls-nested`: the nested chain `f -> h -> g -> feed_impl`, its genuineness, controls,
    independent correspondence and kernel-text limits, 73 checks.
- **Qualification.**
  - One complete immutable release-tier run passed **117/117** in 16 060 s, with the 60 s replay limit unchanged.
  - An earlier complete run failed, 115/117, and is recorded separately: a missing classification row for the new
    `call` directive (fixed), and a load-induced Lean replay timeout (not an M1 regression).
- **Records:** `ci/evidence/m1-2026-12-16/`. Results and deviations: `docs/production/m1-results.md`.

### M1.1 closure and the compiled Lean reference (2026-12-18, returned for review)

- **New checks.** Two checks were added, so the release inventory is now **119**:
  - `platform/direct-calls-decoder` (M1.1);
  - `platform/lean-reference-differential`: the interpreted and compiled executions of the Lean reference model
    compared.
- **Qualification.**
  - Three complete releases of M1.1 alone failed and are recorded separately:
    - 116/118: a genuine native/Lean input-language mismatch, corrected;
    - 117/118 and 116/118: Lean replay timeouts under load.
  - A first release of the combined snapshot failed in its setup, before any check ran; corrected.
  - One complete immutable release-tier run of the combined M1.1 and compiled-reference snapshot then passed
    **119/119**, with the 60 s replay limit unchanged.
- **Records:** `ci/evidence/m1.1-2026-12-17/`. See `docs/production/m1.1-closure.md` and `docs/lean-reference.md`.

### Increment D: S1's combined conditional contract (2026-12-20, accepted)

- **New check.** `platform/production-keel-s1-alternatives` is registered, with 31 checks, so the release inventory is now **123**.
- **Qualification.**
  - One complete immutable release-tier run passed **123/123** in 18,749 s.
  - The focused gate passed 22/22.
- **What was added.** Increment D adds no resource-transition semantics: the kernel and `ResourceCFG.lean` are unchanged. It adds:
  - `formal/lean/Alternatives.lean`: 21 theorems, none depending on any axiom;
  - two independent validators, native `crust combine` and reference `src/contracts/combine.py`, which produce byte-identical receipts.
- **Results:** `docs/production/increment-d-results.md`.

**Production inventory after S1 acceptance (2026-12-20).**

| Kind | Record |
|---|---|
| Combined conditional function contracts | **1**: `kl_http_request_body_complete` (Keel `ee63966`, http_connection.c:613–620), a verified production API under explicit conditional premises: `verified_under_conditional_premises`, `premises_discharged: false`. Not unconditional C correctness; no trusted premise is discharged |
| Conditional entry alternatives | **2**: S1 A (no connection, Q1) and S1 B (a connection, P1), each verified by both routes |
| Individually verified providers | the 5 verified buffer-reader providers (unchanged), and S2 `conn_body_complete` verified in its own unit (its committed receipt) |
| Direct modular call sites (production) | **1**: S1 B → S2 by `call_nullable` (M1.2), S2's contract consumed without flattening |
| Conditionally verified indirect dispatch sites | **3** (unchanged): on_body, `conn_body_error` (S4), `conn_body_complete` (S2) |
| Buffer-reader obligations discharged | **14 of 19** (unchanged); F1 and F7 partial; C1–C3 open |
| Complete production lifecycles | **0** |

**Freezes.** Increment D and all existing executable resource semantics are frozen after hosted qualification. The deferred capabilities stay deferred: destroy dispatch, general container-of reasoning, connection-level lifecycle semantics.

**Keel pin.** The qualified pin stays at `ee63966`. Keel 4.0 will rename private cross-unit `kl_*` symbols to `kl_internal_*`, a mechanical rename (for example `kl_http_conn_resumed_this_iteration` becomes `kl_internal_http_conn_resumed_this_iteration`). CRust's harnesses cite such names by string.
- A future re-pin will update the references from Keel's published mapping.
- It will re-qualify against the actual correspondence, and will not be combined with the generality assessment.

### S1 increments A–C and M1.2 nullable direct application (2026-12-19)

- **New checks.** Three checks are registered, so the release inventory is now **122**:
  - `platform/entry-conditions`: S1-C, 50 checks;
  - `platform/nullable-calls`: M1.2, 51 checks, including five injected kernel faults, each observable against
    Lean;
  - `platform/production-keel-s1`: 19 checks.
- **Qualification.**
  - One complete immutable release-tier run passed **122/122** in 21,834 s.
  - An earlier complete run failed, 121/122, and is recorded separately. The cause was a missing classification row
    for the new `call_nullable` directive; the correction was documentation only.
- **Hosted:** see below, when run.
- **Records:** `ci/evidence/m1.2-2026-12-19/`. Results and metrics: `docs/production/m1.2-results.md`.

| Kind | Record |
|---|---|
| S1 `kl_http_request_body_complete` (Keel `ee63966`) | **Not counted as a verified production function** (increment D, the combination, is deferred). Alternative A (no connection) is **conditionally verified** under Q1. Alternative B (a connection) is **conditionally verified** under P1. Both are verified through both routes |
| Modular direct application in production | **First production use of M1.2.** Alternative B applies S2's existing qualified contract by `call_nullable`, pinned to the committed S2 receipt's digests, without flattening |
| Trusted premises | **None added by M1.2.** Q1 is increment C's premise and belongs to alternative A only |
| Conditionally verified production dispatch sites | **3** (unchanged) |
| Buffer-reader obligations discharged | **14 of 19** (unchanged). F1 and F7 are partial; C1–C3 are open |
| Complete production lifecycles | **0** |

## `native_verified` activation (2026-12-07)

See [native-verified.md](native-verified.md).

- **What changed:** the configured native route issues `native_verified` only
  when its phase ledger records every required phase as completed:
  - configuration;
  - compiler identity;
  - source snapshot;
  - admission and lowering;
  - source correspondence;
  - kernel;
  - for `compose`, also the composition binding and the composition.
- **Every receipt** carries the ledger. A `native_verified` receipt states
  `lean_replay: {performed: false}`, the verdict's scope and what it does not
  establish, the executable's digest, and the explicit trusted premises.
- **Unchanged:** `rejected` and `unsupported`, lowering, the kernel, the
  correspondence and all resource semantics. `native_checked` is no longer
  issued.

**`contracts/native-verified-activation`: 49 checks, all passed.**

| Group | Checks |
|---|---|
| Positive: `crust` and `crust-fault`, `verify` and `compose`, issue `native_verified` with the complete ledger | 4 |
| Compiler identity failure (`libclang-cpp`, LLVM records) | 2 |
| Unsupported source constructs (loop, `switch`, `goto`) | 3 |
| Failed source correspondence (`no_validity_check`, `validity_voided`), and the kernel not performed | 4 |
| Semantic rejection | 2 |
| Failed composition binding, and neither kernel nor composition performed | 2 |
| Infrastructure failure (missing, malformed contracts) | 2 |
| Each required phase omitted by `crust-fault` (6 `verify`, 8 `compose`), and the refusal naming it | 28 |
| The production executable ignores, and does not contain, the fault hook | 2 |

Every receipt's assurance statements agree with its ledger. Missing and
corrupted compiler dependencies are controlled in
`platform/standalone-native-route` (84/84 here). Its 21 successful
invocations are now `native_verified`.

**Release tier on arm64 macOS:** 81 passed, 0 failed, 0 blocked, in 6,735 s.

- All 64 receipts and N2's native-route report are unchanged.
- The snapshot equals the working tree, apart from documentation.
- The receipt's executable digest adds about 60 ms end to end in the
  sanitizer build: 749 ms against 686 ms. It is not optimized.

**Hosted standalone rerun: pending.** It requires pushing the activation
commit and the two reproducibility commits below.

**Reproducibility corrections:** two separate signed commits, local and not
pushed.

- `bc47e03`: the standalone base image pinned to `ubuntu:24.04@sha256:168a88cc…c7c391`.
  The registry's digest and a 2026-12-03 pull by another client agree.
- `72ea886`: the hosted Lean archive checked against SHA-256
  `6fe3ce97…ba813fe`, taken from the 2026-12-03 download for the local Linux
  qualification. Its size equals the GitHub metadata. Lean publishes no
  checksum or attestation for v4.19.0, so this is a digest fixed at first
  observation, not a publisher-signed pin.

## N4 standalone qualification of the native route (2026-12-07)

`platform/standalone-native-route` runs the native configured route where
neither Python nor Lean is installed and compares it with two references run
outside: the same executable, and the Python/Lean route. See
[native-standalone.md](native-standalone.md). The proposed `native_verified`
class is in [native-verified.md](native-verified.md); it is
not active.

**Coverage.**

- 49 `verify` cases: allocator-instance providers, factories and
  consumed-record providers, including `no_validity_check` and
  `validity_voided`;
- 3 same-unit `compose` pairs;
- 10 coordinated correspondence corruptions through `crust correspond`;
- 5 infrastructure controls;
- dependency controls: corrupted `libclang-cpp`, both re-signed and unsigned;
  missing `libclang-cpp`; a missing builtin header; both identity records
  patched.

**macOS arm64, sandbox:** Python, Lean, the repository and the driver are
unreadable, and process creation and the network are denied.

- Release regression check: 80 of 80 checks pass:
  - 21 `native_checked`, 22 `rejected`, 14 `unsupported`;
  - each standalone receipt equals the outside receipt;
  - every verify case agrees with the Python/Lean route;
  - no dependency control yields `native_checked`.
- Peak memory, sanitizer build: 187 MB median, inside the sandbox and outside
  alike.
- Release build, separately: 80 of 80 checks pass.
  - End to end: 281 ms median.
  - Compiler identity: 262 ms.
  - Correspondence: 2.6 ms parse and 3.8 ms check.
  - Lowering: 4.2 ms; kernel: 0.1 ms.
  - Peak memory: 69 MB.

**Linux:** qualified in the hosted job `standalone`. See the hosted record
below (run 47855451598: 82 of 82).

**Isolation controls (added at `eda6f19`).** The macOS check now has 84
checks: four controls show that process creation, the network and writes
outside scratch are blocked in the sandbox, with a positive control outside.

**Release tier on arm64 macOS:** 80 passed, 0 failed, 0 blocked, in 6,174 s.

- The snapshot equals the working tree, apart from this record.
- All 64 receipts and N2's native-route report are identical to N2's
  qualification.
- Production evidence is unchanged.

### N4 hosted Linux standalone qualification (2026-12-07)

**Qualifying run:** GitHub Actions run **47855451598**: `ubuntu-24.04` x86-64
runner, unprivileged `runner` user. All five jobs passed.

- Commit `8d280b3`, tree `114f6599d1d6f69e9bbb6acf5749e4accdb76676`.

| Job | Result |
|---|---|
| static | 2 passed |
| kernel | CTest 17/17; 1 passed |
| frontend | separation 70/70; CTest 78/78 and 12/12; 4 passed. Platform tier: 2 Apple-only checks blocked |
| formal and contracts | 63 passed; platform security 1 passed |
| **standalone** | `platform/standalone-native-route` passed: **82 of 82 checks** |

**The 82 Linux checks.**

| Group | Checks |
|---|---|
| `verify` invocations, each equal to the outside receipt and agreeing with the Python/Lean route | 49 |
| `compose` invocations: 2 bound, 1 refused by the composition binding | 3 |
| Correspondence corruptions (`crust correspond`), refused identically inside and outside | 10 |
| Infrastructure controls: missing contracts, malformed contracts, unreadable source, absent source, unknown function | 5 |
| **Invocations (subtotal)** | **67** |
| Image build | 1 |
| Isolation controls (below) | 5 |
| Runner completion | 1 |
| Environment: in-image probe; installed packages | 2 |
| Dependency controls (below) | 6 |
| **Total** | **82** |

Statuses over `verify` and `compose`: 21 `native_checked`, 22 `rejected`,
14 `unsupported`, the same as macOS.

**Environment, asserted inside the image.**

- Absent:
  - `python3`, `python`, `python2`;
  - `lean`, `lake`;
  - `clang`, `clang-22`, `gcc`, `cc`, `c99`, `tcc`;
  - `/usr/lib/python3*`, `/usr/local/lib/python3`, `/opt/lean`, `~/.elan`;
  - the repository's contents (`.git`, `ci`, `src`, `tests`, `formal`,
    `docs`, `CMakeLists.txt`) and the build tree.
- No Python, Lean, Clang, GCC, C preprocessor or LLVM package is installed.

**Isolation controls**, each in the same container configuration:

| Control | Result |
|---|---|
| A fork under the verification limit (`prlimit --nproc=0`) | `/bin/sh: Cannot fork` |
| The same command without the limit | succeeds (positive) |
| Network interfaces | `lo` only (`--network none`) |
| Writing to the root filesystem | `Read-only file system` |
| User and capabilities | uid 10001; `CapEff` 0 |

**Dependency controls.** None yields `native_checked`.

| Control | Result |
|---|---|
| Corrupted `libclang-cpp`, bind-mounted over the package's | `unsupported`, infrastructure: identity differs, `libclang-cpp` |
| Missing `libclang-cpp` | the loader refuses (exit 127); no receipt |
| Modified builtin header | `unsupported`, infrastructure: identity differs, `builtin-headers` |
| Missing builtin header | `unsupported`, infrastructure: identity differs, `builtin-headers` |
| Identity record patched: `libclang-cpp` | `unsupported`, infrastructure: identity differs, `libclang-cpp` |
| Identity record patched: LLVM (`static`) | `unsupported`, infrastructure: identity differs, `libllvm` |

**Identities recorded by the run.**

- **Executable** (Release build): SHA-256
  `26e386a1685214dd2b1fb170d80c6a78fb38a5974c9c782ca363103203742204`.
- **Compiler:** clang 22.1.8 (`llvm-project` `ca7933e4`):
  - `libclang-cpp.so.22.1`: SHA-256 `a99d309f3cadea7fd7203ebec873bc165fc0c9ee0694ba4015c9902a5debf3a3`;
  - LLVM: `static, in libclang-cpp`;
  - builtin headers: SHA-256 `a93e84cdc04e4e0a565de1d75c4fe48d2ee44cca9aa5ba4e71807f00f6b0c9a1`.
- **LLVM archive:** `LLVM-22.1.8-Linux-X64.tar.xz`, SHA-256 `df0e1ecf…0006384`,
  checked by the workflow.
- **Image:** ID `sha256:bb6c41f4a27b85ee402d8c7c1e4f13ca1eaa56cdfe4b009de9dbe9cb884b8497`,
  built from `ubuntu:24.04` with `libc6-dev`.
  **Limitation:** the base is referenced by tag. BuildKit resolves it without
  storing it locally, so its digest was not recorded. The image is not
  reproducible by digest until the base is pinned as `ubuntu:24.04@sha256:…`.
- **Lean:** `lean-4.19.0-linux.tar.zst` from the v4.19.0 release.
  **Limitation:** the workflow verifies no digest of this archive, so it is not
  cryptographically pinned. Lean is used only by the references outside the
  image.

**Performance on the hosted runner** (Release build; medians over the 21
`native_checked` invocations inside the image):

| Phase | Time |
|---|---|
| End to end | 886 ms |
| Compiler identity: hashing the 22.1.8 `libclang-cpp`, which contains all of LLVM, and the builtin headers (not optimized) | 868 ms |
| Clang audit and lowering | 3.0 ms |
| Correspondence | 1.8 ms parse + 5.3 ms check |
| Kernel | 0.11 ms |

Peak memory of the same invocations outside the image: 60.7 MB median, 64.7 MB
maximum; inside the image it is not measured. Compiler identity varies with
the runner: it took 584 ms in run 47847632538.

**Defects found by the hosted standalone job and fixed.**

| Run | Commit | Finding | Fix |
|---|---|---|---|
| 47812131253 | `e660a80` | A patched LLVM identity record was **accepted** by the Linux Release build: the record `static` was folded into the code at compile time and never read | `cd9cc42`: each record is read through a `volatile` pointer at run time. Verified on the Linux and macOS Release builds, and by the macOS release tier (80/80). |
| 47812131253 | `e660a80` | The image probe reported the checkout directory, where the package places the executable, as the repository | `cd9cc42`: the probe checks for the repository's contents and the build tree |
| 47837499915 | `cd9cc42` | Passed, but did not yet verify the isolation controls themselves | `eda6f19`: isolation controls on both platforms (run 47847632538 passed) |
| 47847632538 | `eda6f19` | Passed, but the image and compiler identities were not in the log | `8d280b3`: recorded in the summary (this run) |

**The 64 receipts** are unchanged. They are compared at each local release
tier (80/80 at `cd9cc42`'s tree), and the later commits change only the
standalone harness.

## N3 independent native source correspondence (2026-12-07)

The `crust_correspondence` library (`src/correspondence/`) checks, natively and
independently of lowering, that the lowered graph is the source's graph. It
runs before the kernel in `crust verify` and `crust compose`. See
[native-correspondence.md](native-correspondence.md).

- **Status.** Results remain `native_checked`: not production evidence, not
  `native_verified` (N4). The receipt's `assurance` records what ran:
  - native correspondence: performed, or performed and refused;
  - native kernel and composition: performed, or not performed;
  - Lean replay: not performed.
- **Independence.** A separate in-process parse of the same snapshot bytes and
  arguments, with its own graph reader. There is no lowering, audit or kernel
  dependency, enforced on sources, the build target and the archive's symbols
  (`contracts/native-correspondence-boundary`). Clang's parser and layout
  engine remain shared trusted dependencies.
- **Discrepancy controls.**
  - `no_validity_check` and `validity_voided` are refused natively, before the
    kernel, with the qualified message.
  - `CORRESPONDENCE_ONLY` is empty; both remain permanent controls.
  - Lowering and the kernel are unchanged.

**Per-obligation differential** (`contracts/native-correspondence`; with Keel
and BitNet, `platform/native-correspondence-interfaces`). Both checkers emit
complete traces: every obligation evaluation, every path's source and graph
events, the binding, the result and the refusal. The traces must be equal on:

- every configured fixture;
- the coordinated corruptions, which both refuse;
- generated graph and source mutations;
- adversarial sources (unsupported constructs, exploration-limit exhaustion);
- the composition pairs;
- Keel `buf_destroy` and the factory;
- the Keel and BitNet allocator-instance suites.

| | Self-contained | With Keel and BitNet |
|---|---|---|
| Comparisons | 887 | 1,039 |
| Disagreements | 0 | 0 |
| Classified: non-ASCII graph text refused natively (an accepted conservative restriction); Python refuses 19, accepts 6 | 25 | 25 |
| Obligation messages exercised | 156 of 156 | 156 of 156 |

**Frozen reference** (`contracts/native-correspondence-frozen-reference`). The
Python checker gained a reporting-only trace. Across 472 comparisons it
decides identically to its stored revision `ea1a812`, with and without the
trace.

**Discrepancies found during development, none whitelisted.**

- Fixed in the library:
  - an empty-line `IndexError`;
  - negative ordinals;
  - integers beyond 64 bits;
  - Python's ASCII line-break and whitespace rules.
- One harness path defect, fixed.
- One classified class: non-ASCII graph text, refused natively. It is
  accepted as a conservative restriction, with the admitted ASCII encoding
  documented, and is checked mechanically: the native trace must be an exact
  prefix of the Python trace before the refusal.
  - Fixed encoding controls: 9 per host fixture, on 3 fixtures. Four ASCII
    variants must give identical traces; five non-ASCII variants must be
    refused natively.
  - The five classified graphs of the first qualifying run are frozen.

**Performance** (sanitizer builds; medians of 5 runs). The increment over N2
is +0.03–0.07 s on synthetic fixtures and +0.15 s on Keel `buf_destroy`:

- correspondence parse 5–10 ms;
- correspondence check 25–131 ms, dominated by the JSON serialization of the
  unit;
- peak memory +18–25 MB, and +74 MB with Keel's system headers.

**Isolation, preliminary** (`contracts/native-route-isolation`). It passes
with correspondence in the path: no Python, Lean or external compiler, and no
process creation.

**Release tier on arm64 macOS:** 79 passed, 0 failed, 0 blocked, in 6,069 s.
This is the final run, with the fail-closed correspondence guard and the
encoding controls.

- The snapshot equals the working tree, apart from this record's final figures.
- All 64 receipts are identical to N2's qualification, as is N2's native-route
  report.
- Production evidence is unchanged.
- A first run failed 2 checks, both fixed before the qualifying run:
  - `frontend/separation`'s copy list lacked `src/correspondence`;
  - `contracts/native-route` compared a composition report for a pair that
    the composition binding now refuses before composition.

### N3 hosted Linux qualification (2026-12-07)

The accumulated N0–N3 work was pushed by fast-forward to
`qualify-allocator-instances`. These were the first hosted runs of N0–N3.

**Qualifying run:** GitHub Actions run **47784817217**: `ubuntu-24.04` x86-64
(image 20261129.29.1), unprivileged `runner` user. Every job passed.

- Commit `c0785e46fe5d53c2bc609b618a0d37b1f1eed41d`.
- Tree `258d2863ac694758579b7bd0d9bae0d684856cad`.

| Job | Result |
|---|---|
| static | 2 passed |
| kernel | CTest 17/17; 1 passed |
| frontend | separation 70/70; CTest 78/78 self-contained and 12/12 Keel; 4 passed. Platform tier: `platform/ctest-darwin` and `platform/ctest-keel-darwin` **blocked** (Apple-only) |
| formal and contracts | **63 passed, 0 failed, 0 blocked**; platform security 1 passed |

**N0–N3 checks on Linux.** All passed:

- `contracts/native-sized-release`;
- `contracts/native-composition` (N1);
- `contracts/native-route` (N2: 76 route checks, no control `native_checked`);
- `contracts/native-route-isolation`;
- `contracts/native-correspondence`;
- `contracts/native-correspondence-boundary`;
- `contracts/native-correspondence-frozen-reference` (472 comparisons, 0
  differences);
- `contracts/infrastructure-failures` (N0).

**The native correspondence differential on Linux** is identical to macOS:

- 887 comparisons, by origin:
  - 98 fixtures;
  - 17 coordinated corruptions;
  - 588 graph mutations;
  - 138 source mutations;
  - 32 encoding controls;
  - 14 adversarial cases.
- 0 disagreements; 156 of 156 obligation messages exercised.
- The same 25 classified non-ASCII refusals: Python refuses 19 and accepts 6.

**Blocked on Linux** (not run there; not passed):
`platform/native-correspondence-interfaces`, the Keel and BitNet
correspondence differential. It is Darwin-only because the Keel cases use the
macOS SDK's system headers. It passed locally on arm64 macOS.

**Toolchain identities.**

- **LLVM:** `LLVM-22.1.8-Linux-X64.tar.xz`, SHA-256 `df0e1ecf…0006384`, checked
  by the workflow; `llvm-config --version` 22.1.8.
- **Lean:** `lean-4.19.0-linux.tar.zst` from the v4.19.0 release, installed
  root-owned. The workflow verifies no digest of this archive; that is a
  limitation of the record.
- **Keel and BitNet:** pinned at `10fad33` and `ab9e8e8`.

**Compiler identity verification.**

- **Linux:** the release archive ships `libclang-cpp.so.22.1` and no shared
  `libLLVM`, so `crust` links LLVM's component archives. The build records
  `static`. At run time the loaded LLVM must be the executable's own copy or
  the digested `libclang-cpp`, compared by module load address. The receipt
  records `libllvm: static, in libclang-cpp`.
- **macOS:** Homebrew's shared `libLLVM` is digest-checked, as before.
- **Both platforms:** the identity controls patch the recorded `libclang-cpp`
  digest and the recorded LLVM identity, and each patched copy is refused as
  `infrastructure`, naming the component. Locally on Linux, a modified builtin
  header is refused as `builtin-headers`.

**Defects found by the hosted runs and fixed.** None changes verification
semantics.

| Run | Commit | Result | Cause | Fix |
|---|---|---|---|---|
| 47761860460 | `21ea4ef` | formal: 59 passed, 4 failed, 1 blocked | Every native run refused: the build recorded no LLVM digest where LLVM is static (Linux release archives). N1's native-composition measurement parsed BSD `time -l` output. | `d98e1af`: static-LLVM identity, components named on mismatch; portable `wait4` measurement; isolation scans the correspondence sources |
| 47772630515 | `d98e1af` | formal: 62 passed, 1 failed, 1 blocked | The identity control re-signed with `codesign` (macOS-only) | `d523688`: re-signing macOS-only; controls for both identity components |
| 47779476367 | `d523688` | formal: 63 passed, 0 failed, 1 blocked; job failed on the blocked check | The Darwin-only interfaces check was selected in the Linux formal job | `c0785e4`: moved to the platform tier |

The fixes were verified locally before each push:

- on arm64 macOS: native route (76 checks), native composition, isolation;
- in an x86-64 Ubuntu 24.04 container: native verify, the identity controls,
  and isolation as an unprivileged user.

The check inventory stays at 79; one check moved to the platform tier. The 64
receipts come from the qualified route, which these commits do not change. A
full local release regression at the final commit is part of N4.

## N2 native configured route (2026-12-06, local, uncommitted)

`crust verify` and `crust compose` cover allocator-instance providers,
factories and consumed-record providers, plus abstract composition. See
[native-configured-route.md](native-configured-route.md).

- **Status.** Results are `native_checked`. That is not production evidence
  and not `verified_with_trust`.
- **Shared code.** The audit plugin's consumer moved to
  `src/admission/audit_consumer.hpp`, and its configured lowering is the one
  shared function `lowerConfigured`. The plugin's receipts are unchanged.

**Differential against the qualified route** (`contracts/native-route`): 73
checks.

- **46 configured cases:**
  - 16 allocator-instance providers;
  - 25 factories, including contract substitutions and alignment controls;
  - 5 consumed-record providers, and 3 pairs of factory and provider from one
    file.
- **The two routes are equal on:**
  - normalised contracts, profile flags, include, absent and system
    directories, and the target;
  - dependency digests and the token digest;
  - graphs and lowering trust lines;
  - kernel verdicts, guarantees and premises (except the E1–E7 rendering);
  - rejection codes and error classes.
- **Exactly two verdict differences**, enumerated as correspondence-only:
  - `no_validity_check`: native `native_checked`, qualified `unsupported`;
  - `validity_voided`: native rejected, qualified `unsupported`.

  In both, the qualified route's independent correspondence refuses an
  acquisition that no declared descriptor query dominates, while the graphs
  are the same. This is the N3 gap.
- **3 composition pairs.** The native `crust compose` report equals
  `crust-ir --compose` on the qualified route's graphs, at every exit.
- **24 adversarial controls.** None yields `native_checked`:
  - malformed configuration (3);
  - prohibited flags, a reserved macro, a foreign target;
  - missing, malformed, non-integer and oversized contracts;
  - incorrect function selection (3), an out-of-scope contract;
  - compiler identity mismatch (a copy with an altered build-time record);
  - a dependency change (recorded as exactly one changed digest);
  - a header outside the roots, a non-header include;
  - an unreadable source;
  - an injected compiler environment, which is ignored and leaves the receipt
    unchanged.

**Dependency isolation, preliminary** (`contracts/native-route-isolation`):

- `crust` links only LLVM, Clang, libc++, the sanitizer runtime and
  libSystem.
- No source compiled into `crust` creates a process.
- `crust verify` and `crust compose` give `native_checked` with process
  creation denied, with `RLIMIT_NPROC=0` and an empty `PATH`. On macOS they
  also do so under a sandbox denying `process-fork`.
- A control confirms the restriction blocks process creation.
- This is not N4.

**Performance** (arm64 macOS, the sanitizer-instrumented qualification build,
load average 9–14). Medians of 5 native and 3 qualified runs per fixture,
over 6 fixtures:

| | Native route | Qualified route |
|---|---|---|
| End to end | 0.97–1.15 s | 3.09–3.96 s |
| of which Lean replay | — | 0.23–0.32 s (model precompiled; compilation excluded) |
| without Lean | — | 2.64–3.73 s (Python, external Clang processes, correspondence probes) |
| Peak memory | 157–159 MB | about 350 MB |

**Native phases (ms):**

| Phase | Time |
|---|---|
| Configuration and contracts | 1.6–1.9 |
| Compiler identity | 625–779: hashing the loaded `libclang-cpp` and `libLLVM` and the builtin headers, which dominates |
| Token digest | 26–29 |
| Clang audit and lowering | 12–17 |
| Kernel | 1.8–6.9 |
| Receipt | 0.2 |

**Release tier on arm64 macOS:** 75 passed, 0 failed, 0 blocked, in 2,760 s.

- All 64 compared receipts are identical: the 63 existing ones and N1's
  native-composition receipt.
- Production evidence is unchanged.
- The snapshot equals the working tree, apart from this record.

## N0, native sized-release correction and N1 native composition (2026-12-06)

**N0 (committed `19306e6`).** A Lean model or toolchain identity failure, or
any other unexpected exception, in `crust-contracts` is now `unsupported`
(exit 2), with `failure: infrastructure` or `failure: internal`. Exit 1 is
reserved for semantic rejection.

- Control: `contracts/infrastructure-failures`, 8 controls.
- Before the correction, both identity failures exited with status 1.

**Native soundness correction (committed `c557649`).** A token-sized
allocation was accepted natively for a literal release of 0 bytes; Lean
rejects it. See
[native-soundness-sized-release.md](native-soundness-sized-release.md).

- Controls: `contracts/native-sized-release`, with 15 native–Lean agreement
  cases and 1 pinned precision difference.
- No existing judgment changed.

**N1 native composition (local, uncommitted).**

- **Implementation.** `crust-ir --compose`, in the native kernel. It adds:
  - exit capture before export;
  - consumer analysis from supplied states;
  - transport (the Lean `transportExit` conditions);
  - the declaration check and consumer-profile allow-list.

  The acquisition origin (`scalarLocal`) is recorded for the conservative
  evidence normalisation. See [composition.md](composition.md#native-composition-n1).
- **Lean.** A reporting-only runner command, `compose-exits`
  (`composeExitsReport`), was added. No semantics or theorem changed.
- **Standalone behaviour unchanged.** The acquisition-origin field changes no
  standalone result: verdicts and `--witness` output are identical across all
  1,335 corpus graphs.

**Per-exit differential.** The native and Lean reports are compared on the
producer exit-state set, transport acceptance, transported states, consumer
outcomes and verdict, through `compose_compare.py`.

- `contracts/native-composition`: 833 pairs, 0 disagreements.
  - The pairs are the 19 hand-written pairs with their expected verdicts,
    targeted producer, consumer and pair mutations, and 12 seeded generic
    mutations per pair (seed 20261206).
  - 577 exits: 209 transported, 9 transport refusals, 128 consumer
    rejections.
  - Verdicts: 46 accepted, 275 rejected, 512 unsupported.
- `contracts/composition`: every source pair agrees at every exit.
- The Keel conditional pair: accepted by both engines, identical at every
  exit. It remains hypothetical and uncounted.
- **Harness fix during qualification.** The first full run reported one
  disagreement. Both engines had judged the pair unsupported, but the
  comparator also compared producer status, which Lean does not report for a
  decoder refusal. The native report now labels such a producer
  `unsupported`, and the comparator ignores producer status when both
  verdicts are `unsupported`.

**Meaning of the counts.** They are summed over the 833 pairs, from the
native reports. Those are identical, as sets, to the Lean reports for every
pair.

- **Exits:** the distinct per-exit lines of pairs whose producer passed
  analysis. A line is one exit kind (`null` or `exported`) with one actual
  producer exit state; duplicate paths to the same state count once. Null
  exits are included.
- **Transported:** `exported` exits whose transport was accepted.
- **Refused:** `exported` exits whose transport was refused.
- **Consumer rejections:** transported exits from which the consumer's
  analysis rejected.
- **Verdicts:** the aggregate result per pair.

**Final qualification review (N1).**

- **Lean's fresh-name counter and `contentEpoch`** are excluded from the
  comparison. Neither is observable under the admitted consumer profile:
  - The counter (`next`, and natively `nextIncarnation`) is read only by
    acquisition (`AllocationHistory.fresh`; native creation). The profile
    admits no acquisition term.
  - `contentEpoch` is read only by stamped field reads (`readStampedField`,
    `loadMember`, `loadRoot`, `readField`), which the profile excludes.
  - Both values are still carried unchanged by the transport.
- **Identity normalisation** (an identity is named by the slot holding it) is
  exact, because identities are unique in both engines:
  - Lean: `fresh` uses `created next`, then increments `next`.
  - Native: the transport requires the child to be installed and related, and
    installation exists only for projected creations. In a program with a
    projected creation, every creation draws a distinct `nextIncarnation`.
  - The transported state holds exactly the record and the child (the
    transport refuses any other live allocation). Equality, installation and
    relation are therefore preserved, not merely renamed.
- **Unsupported pairs.** Producer status is ignored only when **both** engines
  report `unsupported`. Lean reports that only at its decoding or admission
  boundary (decoder refusal, or `pointerResult`, `consumerProfile` or
  `exitMatchesEntry` failing). Native reports it only at parsing, the same
  admission checks, the slot limit, or a `CR9xx` refusal of the producer.
  Whenever either engine reaches a judgment, the verdicts must be equal, so a
  judgment from one engine against a refusal from the other is reported as a
  disagreement.
- **The comparator cannot conceal transport or consumer disagreement on the
  compared inputs.** Each exit line carries the transport outcome, the full
  canonical transported state and the consumer outcome. Lines are compared as
  sets of complete lines. Only diagnostic `native` fields are removed.
  - The canonical state covers every input of the admitted consumer
    operations: bindings and initialized prefixes, designations, token
    ranges, live allocations, evidence, record cells, installation and
    relation.
  - Native distinctions that print the same way are covered by the consumer
    outcome comparison. For example, a token child and an `entryExtent` child
    both print as evidence `null`, and both refuse literal-size release.
  - This is differential evidence over these inputs, not a proof.
- **Snapshot identity.** The implementation and qualification infrastructure
  are byte-identical to the regressed snapshot. Only this documentation
  changed afterwards.

**Native composition performance.** Measured on the `crust-ir --compose` binary
alone, under `/usr/bin/time -l`, 20 repetitions of the 19 base pairs:

- median 0.10 s and maximum 0.18 s per invocation, including process start;
- peak memory 17.2 MB;
- 8.8 pairs per second sequentially, including process start.

The Lean batch for the same 833 pairs took 2.8 s, excluding model compilation.

**Release tier on arm64 macOS:** 73 passed, 0 failed, 0 blocked, in 2,487 s at
a load average of 8–16.

- The model build took 116 s.
- All 63 receipts are identical to the N0 and correction baseline.
- Production evidence is unchanged; N1 adds none.
- The snapshot equals the working tree.

## Lean graph decoder restructuring (2026-12-06)

The graph decoder in `formal/lean/ResourceCFG.lean` was restructured to cut
compilation time. Nothing else changed: the graph language, decoded `Program`
values, resource semantics, checker behaviour and theorem statements are all
unchanged. The decoder remains part of the trusted boundary
(see [formal/README.md](../formal/README.md)).

**Cause.** Lean's compiler cost grows steeply with the number of chained
failure points in one `do` block. In the reference model:

- `parseProgramCore`, one 350-line loop, took 1,350 s to compile, out of a
  1,613 s build;
- `decodeMemberRelease` took 78 s.

Two plausible alternative fixes were measured and did not help:

- **Indexed operand access:** slower, still compiling after 500 s.
- **`@[noinline]` helpers:** no effect.

The effective fix is structural:

- the numeric operands of a line are decoded with one `mapM natural`, which
  took `decodeMemberRelease` from 78 s to 0.74 s;
- the decoder is a fold of `decodeLine` over the rows, with one small helper
  per line kind;
- whole-program validation is pure `Bool` predicates.

`Option` has no other effects, so each rewrite returns the same value on every
input.

**Formal comparison** of the reference model (commit `029d54f`) with the
candidate, declaration by declaration. Statements and definition bodies are
compared up to bound-variable names, with shared match helpers and auxiliary
names identified by their content:

- All 1,363 theorem statements, including generated equation lemmas, are
  identical. No theorem was removed. The only new theorems are three generated
  lemmas of the new `DecodeState` structure.
- The only definitions that differ are `parseProgramCore`,
  `decodeMemberRelease`, `recordInstruction` and `factoryInstruction`, plus
  the new decoder helpers. The axioms used are unchanged.

**Differential qualification**
([tests/formal/decoder_differential.py](../tests/formal/decoder_differential.py);
reproduction procedure, identities and digests in
[decoder-differential.md](decoder-differential.md)).

- **Method:** the full `repr` of the decoded `Option Program` is compared for
  `parseProgram`, `decodeFunctionGraph` and `decodeProviderGraph`, between the
  frozen reference model (`029d54f`) and the candidate.
- **Corpus:** 1,322 distinct graphs, with SHA-256 `0ec4bb75…`:
  - every graph passed to a subprocess during the release regression (1,252,
    recorded by a scratch capture hook used for that run only);
  - the release receipts;
  - the repository's graph files and the graphs embedded in its Python tests.
- **Supplements:** 41 tool-generated graphs, so that `try_alloc` and
  `scalar_byte_read` also occur in accepted inputs.
- **Variants:** 24 deterministic variants per base graph (seed 20261205):
  - dropped, duplicated, swapped and reordered lines;
  - missing and unexpected operands;
  - invalid, shifted and boundary numerals, including 2^32, 2^64 and non-ASCII
    digits;
  - invalid identifiers and locations;
  - wrong keywords, bad headers, whitespace, empty lines and truncated files;
  - random lines.
- **Extra inputs:** 400 random graphs, plus empty, minimal, oversized-line,
  oversized-file and slot-limit inputs.
- **Result (official, reproducible):** 34,482 inputs (SHA-256 `6f7b7a57…`)
  give 103,446 comparisons with zero differences. This is the official
  decoder differential qualification.
  - Of the corpus graphs, 1,071 are accepted by at least one entry point.
  - Every instruction and terminator keyword occurs in at least one accepted
    input.

**Exploratory runs, kept separately and not part of the official
qualification.** Development runs over a wider set that included scratch
graphs also found no difference:

- 1,040 inputs over the quick corpus;
- 103,698 comparisons over 1,368 graphs;
- the 41 keyword supplements and their variants, run on their own.

This is differential evidence over those inputs, not a proof of decoder
equivalence.

**Release tier on arm64 macOS:** 70 passed, 0 failed, 0 blocked.

- **Receipts:** all 63 compared receipts are identical to the composition
  baseline. Verdicts and graphs are unchanged.
- **Production evidence:** unchanged (production-function 4).
- **Snapshot:** equals the working tree, except the Keel alignment-binding plan
  (§7, documentation only).
- **Load:** the run took 4,432 s at a load average of 17–19 from other
  sessions on the machine, so its total is not comparable with earlier runs.
- **Model build inside the release run:** 131–142 s, against 1,610 s and
  1,707 s in the two previous qualifications.
- **Earlier failed attempt:** the first attempt failed 6 CTest checks because
  the capture hook broke Python 3.13 start-up. The hook was fixed and the
  whole tier rerun.

**Cold compile of `ResourceCFG`.** Three alternating, sequential repetitions on
an Apple M1 Max (10 cores, 32 GB), macOS 26.6.2, with the verified Lean 4.19.0
toolchain. Other sessions kept the load average between 13 and 19.

| Model | Wall | CPU (user + sys) | Peak memory |
|---|---|---|---|
| Reference (`029d54f`) | 1,792–3,072 s | 1,115–1,404 s | 8.0–8.8 GB |
| Candidate | 139–148 s | 186–199 s | 1.2–1.4 GB |

The reference's wall time varies with load and memory pressure; its system
time reached 666 s.

**Decoder execution.** Runtime decoding speed is unchanged:

- The 33,582 development inputs took 251.9 s with the reference and 251.7 s
  with the candidate (6 shards).
- The official run took 147.6 s and 124.0 s under varying load.

**Commits** (signed, on `qualify-allocator-instances`):

| Commit | Content |
|---|---|
| `0ac3b92` | Decoder restructuring, the differential tool and its documentation |
| `bc78c09` | Keel alignment-binding plan and evidence policy (documentation only) |

The committed `ResourceCFG.lean`, `Ownership.lean` and `ci/qualification.py`
are byte-identical to the regressed snapshot. The differential tool is not in
the qualification inventory. Its later reporting changes (corpus digest,
embedded-graph extraction and generated supplements) were exercised by the
official differential run recorded above.

**Hosted Linux.** GitHub Actions run 47602907442 passed every job:

- commit `bc78c09d767844edb31439d92875e81977820282`, tree
  `66eaa4099c24bf3c2cdb1f8652aadf2ea1c8a190`;
- image `ubuntu-24.04` (20261111.635), x86-64; pinned Lean 4.19.0
  (`lean-4.19.0-linux.tar.zst`) and LLVM 22.1.8 (SHA-256 `df0e1ecf…0006384`,
  checked);
- results: static 2/2, kernel 1/1, frontend 4/4;
- formal and contracts 55/55;
- cache security 1/1;
- the two Apple-only CTest classes are blocked.

**Hosted cold model build.** The runner compiles `ResourceCFG` into a fresh
cache before the first check (`ci/qualification.py`). The time from the start
of the qualification step to the first check result is therefore the model
build plus a few seconds of start-up.

| Hosted run (same image) | Model build | Formal qualification step | Formal job |
|---|---|---|---|
| Previous qualified baseline 47566843907 (`029d54f`) | 708 s | 21 min 27 s | 25 min 53 s |
| This run 47602907442 (`bc78c09`) | 107 s | 9 min 24 s | 13 min 8 s |

The model-build figures include the qualification step's start-up interval
before the build. Accepted: from 708 s to 107 s. After this record the decoder,
the formal model, the composition machinery and the qualification inventory are
frozen.

## Checked provider composition (2026-12-05)

[Checked provider composition](composition.md) adds two checks:

- `contracts/composition-graphs`: 19 hand-written producer and consumer graph
  pairs judged by Lean `compose-run`.
- `contracts/composition`: source pairs over both synthetic interfaces, with
  the independent source binding (one configured translation unit only).

**Engines.** Composition is checked by Lean `checkComposition` only; it has no
native counterpart and is not described as verified by two engines. Each
provider is verified by the native kernel and Lean. The report and the Keel
assessment record this as `composition_engine` and `provider_verification`.

It also extends the Keel factory assessment.

**Graph pairs (19).**

- **Accepted (5):**
  - different slot numbering and member ordinals, every exit;
  - literal-sized exits only;
  - a retired temporary in the producer's history;
  - a consumer needing extent evidence when every exit has it.
- **Rejected (9):** the consumer needs extent evidence and one of the two exits
  lacks it, plus these producer and consumer faults:
  - **producer:** `cap` overwritten after the relation; a live loan at export;
    an extra live allocation; descriptor storage invalidated; the descriptor
    cell naming other storage; the child from another instance;
  - **consumer:** the record released with a wrong size; the child released
    twice; the child leaked.
- **Unsupported (5):** alignment 16; another record size; another extent
  member; the descriptor at another offset; a consumer outside the composed
  profile.

**Source pairs.**

- `pool_pair_make → pool_pair_dispose` (`pool_pair.c`) and
  `arena_pair_make → arena_pair_dispose` (`arena_pair.c`) are accepted and
  bound, each within one configured translation unit.
- `pool_pair_make → pool_pair_dispose_len` is unsupported, and the binding is
  refused (different extent member).
- **Cross-translation-unit pairs are refused:** `pool_factory → pool_dispose`
  and `pool_fixed → pool_dispose` (abstract composition accepted, source
  binding refused), and `pool_factory → pool_twin`, whose container is a
  structurally identical declaration in another unit.
- The pool producer against the arena consumer is refused (different
  containers).
- A consumer reading a member outside the profile is refused at lowering.
- **Coordinated corruption:** with the extent premise moved to `max_size` on
  both sides, the engines and the abstract composition accept, and the source
  binding refuses it: "the producer graph's extent ordinal is not member
  `cap`".

**Keel.** The factory remains refused (`CR008` at line 67). Under the
labelled hypothetical alignment premise only:

- `compose-run` from every transported factory exit to `buf_destroy`:
  **accepted**;
- source binding: **bound** (same translation unit, `KlHttpBufReader`, members
  `alloc`/`data`/`cap`);
- not counted.

**Release tier on arm64 macOS:** 70 passed, 0 failed, 0 blocked, in 4,060 s
including the model build. The composition checks take 4.9 s (graphs) and
52.2 s (sources); the Keel assessment takes 18.2 s.

- **Production evidence:**
  - production-function 4, unchanged;
  - production-interface-caller 2;
  - production-refusal-assessment 1 (not counted);
  - production-lifecycle 0.

**Receipts.** 62 receipts were compared with the factory regression; all are
identical in every compared field.

**Lean compile.** 1,521 s, against 1,372 s for the factory model (not strictly
isolated from other light work). The closure changed no Lean or kernel source.

**Toolchain.** `/private/tmp/crust-lean-419` was verified against the
persistent manifest (4,581 files) before the run.

**Identity.** The regressed snapshot equals the working tree; this section was
written after the run.

**Commits** (signed, on `qualify-allocator-instances`):

| Commit | Content |
|---|---|
| `da59d0b` | Lean transport, composed checker, soundness theorem and the `compose-run` runner command |
| `f524c95` | Independent source binding (one configured translation unit) |
| `4f23780` | Fixtures, registration and documentation |

The committed implementation, tests and qualification configuration equal the
regressed snapshot. The only difference is the timing figures in this file,
written after the run.

**Hosted Linux.** GitHub Actions run 47560925575 passed every job:

- commit `4f2378088423394ed7a878cbace5d1beb734667e`, tree
  `ca2ae9d779489fc0a20aac189895125af4945d7a`;
- image `ubuntu-24.04` (20261129.29.1), x86-64; the same pinned Lean 4.19.0
  (`lean-4.19.0-linux.tar.zst`) and LLVM 22.1.8 (SHA-256 `df0e1ecf…0006384`,
  checked) as before;
- results: static and kernel 3/3, frontend 4/4;
- formal and contracts 55/55, including `contracts/composition-graphs` and
  `contracts/composition`;
- cache security 1/1;
- the two Apple-only CTest classes are blocked, as before.

The Keel composition assessment runs on arm64 macOS only, like the other Keel
production assessments.

## Factory route: Keel buffer-reader factory (2026-12-05)

[Exported-record construction](exported-records.md) adds three checks:

- `contracts/exported-records-graphs`: 36 hand-written graphs; the kernel and
  Lean agree on all.
- `contracts/exported-records`: 19 synthetic source fixtures, 4 contract or
  alignment substitutions and 4 coordinated mutations.
- `external/production-factory-keel-assessment`, evidence class
  `production-refusal-assessment`.

**Synthetic suite.**

- **Verified (3):** `pool_factory`, `arena_factory`, `pool_fixed`. Native runs
  with the address sanitizer cover 54 schedules each: allocator valid or
  invalid, three acquisition-failure schedules, and nine converted inputs.
  - 9 runs construct, and each result is destroyed as `buf_destroy` would
    destroy it; the allocators check size and instance.
  - 0 leaks.
- **Rejected (11):**
  - `CR004`: a leak on partial construction, or NULL after success;
  - `CR008`: a wrong cleanup size, an unchecked or zero capacity, `cap` from
    the limit or a constant, the size local reassigned, `cap` stored before
    the child;
  - `CR006`: the descriptor never stored;
  - `CR007`: the child extracted before export.
- **Unsupported (5):**
  - the conversion of a discarded formal;
  - a NULL callback;
  - a read-back of the capacity;
  - two correspondence controls: a missing validity check, and a validity
    check voided by a descriptor write.
- **Substitutions:** extent member `max_size` (`CR008`); owned member `alloc`
  (unsupported); exit alignment above the guarantee (`CR008`); no declared
  alignment (`CR008`).
- **Mutations:** the engines accept each; correspondence refuses each.
  - callback addresses exchanged between members;
  - capacity comparison weakened to `>=`;
  - validity query removed;
  - extent member moved with its exit premise.

**Keel factory.**

- **Unconditional:** refused, `CR008` at line 67 (typed access without
  alignment evidence). This is the production result.
- **Conditional:** under the labelled hypothetical
  `crust.dependency.keel-allocator-alignment`, `verified_with_trust` (graph
  `f2ad3b3f…`). `compose` finds the exit compatible with `buf_destroy`'s entry.
  - Controls: a consumer premising extent member `len`, or alignment 16, is
    `incompatible`.
  - Not counted.

**Release tier on arm64 macOS:** 68 passed, 0 failed, 0 blocked, in 3,976 s
including the model build.

- **Production evidence:**
  - production-function 4, unchanged;
  - production-interface-caller 2;
  - production-refusal-assessment 1 (not counted);
  - production-lifecycle 0.
- **Toolchain:** `/private/tmp/crust-lean-419` was verified file by file
  against the persistent manifest before the run (4,581 files).
  - The persistent copy under the home directory is not used by the hardened
    model cache: the home directory carries an extended ACL, which the cache
    refuses by design.

**Receipts.** 57 receipts were compared with the previous regression
(`/private/tmp/crust-p6-qual`).

- 54 are identical in every compared field.
- 3 (the synthetic consumed-record receipts) differ only in the E1–E7 trust
  text corrected at `39fb492`. Their graphs, verdicts and other trust lines
  are identical.

**Lean compilation.** Measured one compile at a time on this machine: 1,218 s
at `39fb492`, against 1,372 s with this route (+12.6%).

**Identity.** The regressed snapshot equals the committed implementation,
tests and configuration. Only `docs/production/buffer-factory.md`,
`docs/production/http-body-reader-buffer.md` and this section differ; all were
written after the run.

**Commits** (signed, on `qualify-allocator-instances`):

| Commit | Content |
|---|---|
| `6172901` | Kernel and Lean: the factory route and the provider-entry compatibility theorem |
| `2722a33` | Lowering and independent source correspondence |
| `2bf95f4` | Fixtures, registration and documentation |

**Hosted Linux.** GitHub Actions run 47525882520 passed every job:

- commit `2bf95f4df2bd7888ce40cf34f88e11731ae94b5a`, tree
  `74731ec689ddeba562d462dd8152290d72f3682a`;
- image `ubuntu-24.04` (20261129.29), x86-64; the same pinned Lean 4.19.0 and
  LLVM 22.1.8 as before;
- results: static 2/2, kernel 1/1, frontend 4/4;
- formal and contracts 53/53, including `contracts/exported-records-graphs` and
  `contracts/exported-records`;
- cache security 1/1;
- the two Apple-only CTest classes are blocked.

**Platform split.**

- The production-function receipts and the Keel factory assessment run on
  arm64 macOS only.
- The engines, the graphs and the synthetic fixtures are qualified on both
  platforms.

**Wording versus semantics.** The three receipt differences in this regression
are wording only: the E1–E7 trust text corrected at `39fb492`. No graph,
verdict or other trust line changed.

**Toolchain used for the macOS run.**

- `/private/tmp/crust-lean-419`: Lean 4.19.0, arm64-apple-darwin, `lean`
  SHA-256 `5c1fe58d…`, `library_sha256` `1e5731dd…`.
- It was verified file by file (4,581 files) against the per-file manifest of
  the persistent read-only installation
  `~/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64.sha256`.
- That installation itself is not usable by the hardened cache: the home
  directory carries an extended ACL. The policy is unchanged.

## First production provider: Keel `buf_destroy` (2026-12-05)

[Consumed-record providers](consumed-records.md) add three checks:

- `contracts/consumed-records-graphs` (26 graphs);
- `contracts/consumed-records` (23 synthetic source controls);
- `external/production-function-keel-buf-destroy` (the unmodified production
  function, replayed against its committed receipt).

**Release tier on arm64 macOS.**

- The first run gave 63 passed and 1 failed. `platform/lean-model-cache-security`
  failed in its harness setup, before any CRust code ran: the Lean 4.19.0
  toolchain under `/private/tmp` had lost 3,274 files, including every Lake
  `.olean`, to the operating system's periodic temporary-file cleanup.
- The 1,307 surviving files were confirmed byte-identical to the official
  `lean-4.19.0-darwin_aarch64` release, whose `lean` matches the pinned
  `lean_sha256` (`5c1fe58d…`). Only the missing files were restored from that
  release.
- The failed run is preserved locally (`/private/tmp/crust-p6-qual-failed1`).
  It is also archived outside temporary storage, read-only, with its SHA-256
  (`~/.local/share/crust/qualification-records/2026-12-05-provider-regression-failed1.tar.zst`).
- The second run gave 64 passed, 0 failed and 0 blocked. Production-function
  evidence: 4 passed.

**Receipts.** 53 receipts were compared with the frozen D3c baseline. Graphs,
verdicts, established properties and every correspondence field are
unchanged. Only build metadata differs:

- the Lean model hashes;
- `audit_sha256` and `profile.namespace_sha256`.

In the failed run the toolchain `library_sha256` also differed, because of the
purged files. The second run's library hash equals the baseline's.

**Time.** Checks took 1795 s (D3c second run: 3534 s; first run: 2039 s). The
three new checks take about 50 s.

**Toolchain integrity incident (environmental, not a verifier defect).**

- The failure was caused by the host deleting toolchain files from temporary
  storage. No CRust component, receipt or model-cache check was at fault, and
  no check was weakened. The cache-security check refused the damaged toolchain
  as designed.
- After restoration, every one of the 4,581 entries of the toolchain was
  confirmed byte-identical to the official `lean-4.19.0-darwin_aarch64.tar.zst`
  (329,275,227 bytes; SHA-256 `94d4246f…94cea7`; GitHub publishes no digest for
  this asset). Its `lean` matches the pinned `lean_sha256`.
- Subsequent local qualification should use a complete verified installation
  outside temporary storage:
  `~/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64`. It is
  read-only, has a per-file SHA-256 manifest, and its `lean` matches the pin.

**Identity.** The committed implementation, tests and configuration equal the
regressed snapshot. Only `docs/qualification.md` differs: the provider section,
written after the run.

**Commits** (signed, on `qualify-allocator-instances`):

| Commit | Content |
|---|---|
| `ff5c966` | Kernel and Lean: entry premises and member-sized release |
| `f083f55` | Lowering and independent source correspondence of the entry contract |
| `d09dbee` | Contracts, production receipt, qualification registration and documentation |

**Hosted Linux.** GitHub Actions run 47484706945 passed:

- commit `d09dbee428db659a2ee9288085420502b9c50bba`, tree
  `52597eecfba0ffe318de28970fcae36076ac658e`;
- image `ubuntu-24.04` (20261129.29), x86-64, unprivileged `runner` user;
- toolchains: `lean-4.19.0-linux` installed root-owned in `/crust-toolchain`,
  and LLVM 22.1.8 (`LLVM-22.1.8-Linux-X64.tar.xz`, SHA-256 `df0e1ecf…006384`,
  checked);
- results: static 2/2; kernel 1/1; frontend 4/4; formal and contracts 50/50,
  including `contracts/consumed-records-graphs` and `contracts/consumed-records`;
  cache security 1/1. Blocked: the two Apple-only CTest classes.

Production-function checks are registered for Darwin only. The Keel receipt is
therefore macOS evidence: Clang 22.1.8 with arm64 macOS SDK headers, Keel at
`10fad33`. Hosted Linux qualifies the engines, the graphs and the synthetic
source controls.

**Classification.**

- One verified target production provider (`buf_destroy`), and three of the
  nineteen target obligations (X1–X3), all under explicit entry premises
  E1–E7.
- Four production-function receipts in the inventory.
- No new production-interface-caller evidence and no complete production
  lifecycle.

**Receipt correction (`39fb492`).** The final provider review found that the
receipt committed at `d09dbee` stated E1–E7 incompletely. These elements were
missing:

- E1: the record is the whole allocation, with the configured, source-checked
  layout;
- E2: the receiver is non-null, and there is one resource with one owner;
- E3: no other owner and no outstanding loan;
- E4: captured provenance does not depend on later descriptor contents;
- E5: captured extent K > 0;
- E6: replacement ends the relation.

The receipt's witness also recorded `library_sha256` `e80d…`. That is the
identity of the damaged toolchain during the incident; the correct value is
`1e5731…`, which matches the committed baseline evidence. The production replay
does not compare witness metadata, so it did not detect this.

- **Fix.** Lowering now reports structured premise keys only.
  `src/contracts/entry_premises.py` derives the receipt text from the
  contract's `entry` object, and the driver refuses incomplete inventories.
  The new `contracts/entry-trust-inventory` check makes this permanent: it
  catches the old receipt, and 112 mutations.
- **Unchanged:** the graph `28b93fd5…`, the lowered graph, the verdict, the
  Lean model hash, the formal properties, the entry-state semantics and the
  correspondence. The entry contract and the engines were not touched.
- **Affected qualification (arm64 macOS):** static, contracts and production
  passed 24 of 24.
- **Hosted Linux:** GitHub Actions run 47488261865 passed every job, at
  commit `39fb4923a80464555dca8d5aa33dc11c8fe1797b` (tree
  `99b4c7693f15c927977193c715fc29c3e4c8a9c3`), on the same image and toolchains:
  - static 2/2, kernel 1/1, frontend 4/4;
  - formal and contracts 51/51, including `contracts/entry-trust-inventory`;
  - cache security 1/1.

  The two Apple-only CTest classes are blocked.

**Frozen provider baseline:** `39fb492` (tree `99b4c769…`).

- The production receipt is qualified on arm64 macOS only.
- The engines, graphs and synthetic fixtures are qualified on both arm64
  macOS and x86-64 Linux.

## D3c ownership-bearing record members (2026-12-04): qualified baseline

[D3c](owned-fields.md) adds `contracts/owned-fields-graphs` and
`contracts/owned-fields`.

- **Release tier on arm64 macOS.**
  - The first run gave 61 passed, 0 failed and 0 blocked, with 42 D3c graphs.
  - Review then added six permanent negative graphs:
    - a test of an uninitialized field;
    - extraction from an uninitialized field;
    - extraction from a discharged field;
    - a test after release without a null assignment;
    - a test after extraction without a null assignment;
    - an acquisition into an undeclared slot.
  - The second run gave 61 passed, 0 failed and 0 blocked, with 48 graphs. Its
    53 receipts are semantically identical to the first run's.
- **Receipts.** 44 receipts were compared with the D3b run. They are not
  byte-identical. Graphs, verdicts, established properties and every
  source-correspondence field, including `checked`, are unchanged. Only
  build-dependent metadata differs:
  - Lean model hashes in `witness`;
  - `audit_sha256` and `profile.namespace_sha256`;
  - translation-unit AST addresses in `typed_store_ranges`;
  - the run root inside `dependencies` keys, with identical contents.
- **Time.** In the first run checks took 2039 s (D3b: 1518 s) and the Lean
  model build took 602 s (D3b: 353 s). The second run took 3534 s and 2059 s
  with no implementation change, so the variation is environmental. The two D3c checks take about 91 s. The rest of the
  increase is spread over checks D3c does not touch (for example
  `frontend/ctest` rose from 291 s to 420 s and `external/ctest-keel` from
  37 s to 62 s), which indicates machine load.
- **Identity.** Implementation, tests and configuration are byte-identical to
  the regressed snapshot; three documentation files changed after it.
- **Commits:** `1b1378d` (the D3b qualification record), then `e2267ab`,
  `6bcba5f` and `cceab5a`.
- **Identity:** commit `cceab5a54ae2b595b71697d9b0b501654ddfe241`, tree
  `6d3ed1b1dcf7e965406d9b35c9e051e9263ae79b`. Implementation, tests and
  configuration are byte-identical to the second regressed snapshot. Only
  documentation changed after it.
- **Hosted Linux:** run 47427767018 passed all four jobs. The `formal` job
  passed 48 of 48, including `contracts/owned-fields-graphs` and
  `contracts/owned-fields`.
- D3c is qualified on arm64 macOS and x86-64 Linux, and **frozen as the
  qualified baseline**. Horizontal capability development is frozen. Further
  capabilities are admitted only as dependencies of a selected production
  target. D2 has not been started.

## D3b allocator-descriptor members (2026-12-04)

[D3b](descriptor-fields.md) adds `contracts/descriptor-fields-graphs` and
`contracts/descriptor-fields`.

- **Release tier on arm64 macOS.**
  - The first run gave 58 passed and 1 failed. `contracts/typed-instances`
    failed in its harness, not in either engine: D3b passes the declared
    descriptor type to the shared record-layout callback
    (`records(tag, descriptors)`), and the D3a harness still supplied a
    one-argument callback, raising `TypeError`. The harness callback now
    accepts the extra argument, as `check.py` does; no expectation changed.
    The failed run is preserved locally (`/private/tmp/crust-d3b-qual-failed1`).
  - The second run gave 59 passed, 0 failed and 0 blocked.
- **Receipts.** 34 receipts were compared with the D3a run. They are **not**
  byte-identical. Graphs (`graph_sha256`), verdicts and established properties
  are unchanged. Descriptive metadata differs:
  - the `source_correspondence.checked` description of the seven verified D3a
    typed-instance receipts (`pool_mixed`, `pool_pointer`, `pool_siblings`,
    `pool_reacquire`, `two_pools`, `arena_mixed`, `arena_pointer`) now also
    names "descriptor member stores and reads, and the allocator operands
    that use them";
  - build-dependent metadata: Lean model artifact hashes (the model changed),
    the audit-plugin hash, and translation-unit AST addresses.
- **Time.** Checks took 1518 s (D3a: 1597 s); the Lean model build took
  353 s (D3a: 590 s). The two D3b checks add about 51 s.
- **Identity.** Implementation, tests and configuration are byte-identical to
  the regressed snapshot; three documentation files changed after it.
- **Commits:** `fa8be93`, `1d2c3dc` and `04189cf`.
- **Identity:** commit `04189cf28f87bed8ed5aec2536a1b2114e77e7dd`, tree
  `e35ae72c4c6d78d6440b4f278c95f76deee35fcc`. Implementation, tests and
  configuration are byte-identical to the regressed snapshot; three
  documentation files changed after it.
- **Hosted Linux:** run 47379555510 passed all four jobs. The `formal` job
  passed 46 of 46, including `contracts/descriptor-fields-graphs`,
  `contracts/descriptor-fields`, `contracts/typed-instances-graphs` and
  `contracts/typed-instances`.
- D3b is qualified on arm64 macOS and x86-64 Linux.

## D3a typed records in allocator-instance allocations (2026-12-04, local)

[D3a](typed-instances.md) adds `contracts/typed-instances-graphs` and
`contracts/typed-instances`.

- **Release tier on arm64 macOS.**
  - The first run gave 56 passed and 1 failed. The `sizeof` fixture
    `undersized_access` is now rejected by both engines (`CR008`) instead of
    refused at the frontend. This is an improvement: an unsupported source
    construct became a checked semantic rejection.
  - Its expectation was updated, and the reason is documented in
    [sizeof-extents.md](sizeof-extents.md).
  - The final run gave 57 passed, 0 failed and 0 blocked.
- **Receipts.** 19 receipts are identical on every semantic field and graph.
- **Commits:** `e9ded36`, `ea29cf8` and `5db0943`.
- **Identity:** commit `5db0943861f38ee249f899119498a61924bf493b`, tree
  `51bd9c2c3e3192976497fc42f4a44f97e8fe65c9`. Implementation, tests and
  configuration are byte-identical to the regressed snapshot; three
  documentation files changed after it.
- **Hosted Linux:** run 47322262687 passed all four jobs. The `formal` job
  passed 44 of 44, including `contracts/typed-instances-graphs`,
  `contracts/typed-instances` and `contracts/sizeof-extents`.
- D3a is qualified on arm64 macOS and x86-64 Linux.

## D1 typed records: mixed integer and data-pointer members (2026-12-04)

[D1](typed-records.md) adds two checks to the canonical inventory, both
self-contained in the `contracts` group:

- `contracts/typed-records-graphs`: 35 hand-written graphs. The kernel and Lean
  agree on all 35, and Lean derives the returned value of 7.
- `contracts/typed-records`: 16 synthetic fixtures through the configured
  driver:
  - 7 verified, with Lean-derived values equal to native AddressSanitizer
    values;
  - 3 rejected;
  - 6 refused as unsupported;
  - 5 graph changes that both engines accept and source correspondence
    refuses.

These are qualification fixtures, not production evidence.

**First full run (failed, preserved).** The release tier on arm64 macOS, run
on the pre-commit working tree, gave 53 passed and 2 failed. Results are in
`/private/tmp/crust-d1-qual/results` on the qualification host.

- `static/arithmetic-inventory`: the two new opcodes had no numerical
  classification, and a comment inside the `Op` enum broke the inventory
  parser.
  - Correction: the comment moved out of the enum.
  - `docs/arithmetic-consumers.md` now classifies `store_pointer`,
    `test_pointer` and `typed_record`.
- `formal/differential-resource_cfg`: the Lean case file
  `tests/contracts/shared_field/FieldCases.lean` still built cells as integer
  values.
  - Correction: it now builds `CellValue.int` cells, as `LifetimeCases.lean`
    already did.

**Final full run (passed).** The release tier on arm64 macOS gave 55 passed, 0
failed and 0 blocked:

- production-function: 3 passed;
- production-interface-caller: 2 passed;
- total time: 2,399 s.

Provenance:

- **Snapshot.** The snapshot manifest is byte-identical to the tree of commit
  `68d6c2776f983c2e76efa4e6a5cf8a49e675219a` (tree
  `ae86782b3e2a12754ea0a75728e8f5304d692a8b`). The commits were created while
  this run was in progress. The identity was checked afterwards against a
  `git archive` of that commit.
- **Engine changes** are in `c60fb6a`.
- **Frontend and correspondence** are in `49d3e0a`.
- **Registration and documentation** are in `68d6c27`.

**Procedural deviation.** The three D1 commits were created while the final
regression was still running, before the qualification and the authorization
to commit that the process requires. They were accepted because the regressed
snapshot is byte-identical to the committed tree. History was not rewritten.
Future increments are committed only after their full qualification passes and
committing is explicitly authorized.

**Unchanged receipts.** The regenerated receipts were compared with the
committed ones on status, ownership, requirements, guarantees, lowering, source
correspondence, contract digest and graph digest:

- allocator Stage A (`acquire_pair`, `recopied`);
- Stage B (`staged_pair`);
- typed memory (`pair`, `triple`).

All are identical, including the graphs. All-`int` records still lower to the
legacy `integer_record` form.

**Hosted Linux.** Run 47294957858 on `68d6c27` passed all four jobs: static,
kernel, frontend and formal. The `formal` job ran 42 checks, all passed,
including both D1 checks. D1 is qualified on arm64 macOS and x86-64 Linux.

## `sizeof(T)` allocation extents (2026-12-04)

Check `contracts/sizeof-extents` (self-contained tier, `contracts` group) adds
[the extension's qualification](sizeof-extents.md). It uses 16 fixtures on a
synthetic allocator interface, plus foreign-target refusals. These are
qualification fixtures, not production evidence.

**Regression on macOS/APFS (arm64) with the extended build.** The whole
inventory was run with the extended build: self-contained, external and
platform tiers.

- **Result:** 53 of 53 checks passed. The Keel CTest checks were run
  separately with `CRUST_KEEL_SOURCE` configured.
- **Unchanged receipts.** Results identical to the committed receipts: status,
  ownership, requirements, guarantees, lowering, source correspondence,
  contract digest and graph digest. The comparison covered:
  - allocator Stage A (`acquire_pair`, `recopied`);
  - allocator Stage B (`staged_pair`);
  - the three production function receipts.
- **Hosted Linux.** The new check is selected by the hosted `formal` job.
  - Run 47225214253 (`9687a70`) confirmed every x86-64 Linux layout value, including `struct wide` = 32, and every kernel and Lean verdict. It failed only because the harness misclassified the two intentional-leak `CR008` fixtures: LeakSanitizer, on by default on Linux, ended them before the tracker reported. This was a harness defect, not a verifier defect.
  - `42c535f` disables leak detection only for fixtures marked `intentional_leak` in `suite.json`; AddressSanitizer errors are still reported for every fixture.
  - Run 47242820970 (`42c535f`) passed all four jobs (static, kernel, frontend, formal). The extension is qualified on arm64 macOS and x86-64 Linux.

## Commit history rewrite (2026-12-03)

The 15 commits after `a4679ff` were rewritten to remove attribution trailers
from their messages, and force-pushed. Their trees, authors, dates and
signatures were preserved, apart from two changes:

- **Re-signing.** Each commit was re-signed with the same key.
- **Path redaction.** In three evidence files, a local scratch-directory path
  was replaced with `/private/tmp/crust-scratch`:
  - `tests/contracts/allocator_instances/receipts/resource_mutation/harness.diff`;
  - `tests/contracts/lean_model/receipts/benchmark_run.sh`;
  - `tests/contracts/lean_model/receipts/hardening/benchmark_run.sh`.

Two of those files have digests in the recorded snapshot manifests
(`tests/contracts/lean_model/receipts/infrastructure-manifest.sha256` and
`hardening/hardened-manifest.sha256`). The digests there describe the
original bytes and no longer match the redacted copies in the repository.
The archived snapshots keep the original bytes and still verify against
those manifests.

The documents above use the new commit identities. Recorded evidence files
keep the identities current when they were written:

- the `source-state.txt` files;
- `ci/evidence/cross-platform/hosted-linux-summary.txt`;
- `ci/evidence/cross-platform/macos-source-state.txt`;
- the hosted CI run records.

| Original | Rewritten | Commit |
|---|---|---|
| `de378a1` | `4ad0c7c` | Rewrite the README around CRust's purpose, guarantees and evidence |
| `3ebc5e8` | `90fdedf` | Record cross-platform qualification evidence |
| `7272db5` | `deab45e` | Install the hosted Lean toolchain under a private root-owned directory |
| `40f9364` | `5444233` | Keep the hosted Lean toolchain and model cache off ACL-bearing /home |
| `d6c3cd7` | `66bee8f` | Record the Linux baseline, inventory defect and portability evidence |
| `8070825` | `5e1cb4f` | Port the compiled-model cache's security checks to Linux |
| `3fbd557` | `6de994e` | Establish one qualification inventory for hosted CI and frozen runs |
| `5b27b55` | `2c0903b` | Run deliberately leaking allocator fixtures without LeakSanitizer |
| `472bf45` | `83c232d` | Correct the numerical inventory for allocator-instance operations |
| `1407813` | `7be8771` | Build LLVM clients and Clang plugins against the pinned LLVM's ABI |
| `2b1d03d` | `4c50941` | Harden the shared compiled Lean model cache |
| `7ce4546` | `a22e5a7` | Document F3, allocator-instance and shared-model qualification |
| `4a0776b` | `bef9e29` | Compile the Lean model once per exact model version |
| `7553110` | `1221d40` | Qualify declaration-bound allocator instances |
| `feab8ea` | `53e3ea1` | Complete F3 sequential ownership: owned-child authority and composed callers |

## Release regression wrapper (permanent)

`ci/release-pinned.sh` runs the release tier over an immutable snapshot of the working tree. It does the
following:
- builds a fresh sanitized build;
- clones every external pin afresh and checks its revision, clean tree and tree hash before and after;
- checks the snapshot's SHA-256 manifest at the end;
- since the L3 admission and soundness bridge closure, fingerprints the built executables and libraries
  (`artifacts.before.sha256`) and the source working tree after the build, and checks both again after
  qualification (`artifacts-final`, `source-final`).

A run whose fingerprints change is invalid. Executable artifacts are never rebuilt or modified during
qualification.

```
ROOT=<scratch> LEAN=<installed lean 4.19.0> bash ci/release-pinned.sh
```


## L3 non-vacuity check (`contracts/dispatch-nonvacuity`)

`tests/contracts/dispatch/nonvacuity/qualification.py --lean <lean> --modules <compiled model>` checks that the
principal L3 soundness theorems apply to admitted dispatch states:
- kernel-checked witnesses in `formal/lean/L3Witness.lean` (axioms `propext` and `Quot.sound` only);
- interpreter-evaluated evidence on the production `on_body` dispatch and a suite caller, covering retained,
  replaced and null outcomes, with valuations for the semantic premises.

It is a release-tier check, registered at L3 final acceptance; the release inventory is now 112 checks. It was
qualified on its own after the complete 111/111 release of the L3 final invariant closure; the two results are
recorded separately (`docs/production/l3-soundness.md`).
