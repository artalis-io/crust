# N2: native configured verification route — architectural assessment (read-only)

Status: **read-only assessment (2026-12-06) at `67fd4c9`; implemented as [native-configured-route.md](native-configured-route.md).**

**Objective.** Expose the already supported configured routes through the
native `crust` executable, with neither Python nor Lean needed during ordinary
verification:

- the allocator-instance provider;
- the exported-record construction (factory);
- the consumed-record provider;
- composition.

**Answer.**

- **Most of the hard parts are already native.**
  - Contract binding: `bindContracts`, using `llvm::json`.
  - Configured lowering: the same code the plugin runs, in `lowering.hpp` plus
    `audit.cpp`.
  - The kernel: `verify`, `checkInstructionForms`, `compose`.
- **N2 is mainly a driver.** It needs:
  - pinned configuration parsing;
  - an in-process compilation equal to the qualified profile;
  - contract normalisation;
  - the plugin's configured-lowering block shared with the frontend;
  - a receipt with explicit error classes.
- **N2 does not deliver qualified production verification.** Independent
  source correspondence (N3) is mandatory for that. An N2 receipt must say
  explicitly that correspondence was not performed, and must use a status that
  cannot be mistaken for `verified_with_trust` production evidence.

## 1. What `crust-contracts` does on the configured route

| # | Responsibility | Where today | Native today |
|---|---|---|---|
| 1 | **Configuration parsing.** The configuration consists of: source, `-I`, `-D`, `--system`, `--target`, `--cflag`, `--contracts`, `--admit-function`, `--lean`. The flag whitelist (`configuration_flags`) allows the native triple only, `-f[un]signed-char` and arm64 `-mcpu`, a restricted `-D` grammar, and reserves `CR_`/`CRUST_`. | `check.py:318-341`, `translation.py:50-81` | **None.** `frontend.cpp` takes only `CMD [-p DIR \| --contracts FILE] source`. |
| 2 | **Compiler pinning.** Clang 22.1.8, the effective triple, a header snapshot behind a VFS overlay, the profile flags (`--no-default-config -std=c11 -nostdinc -fno-modules -pedantic-errors -Werror`), dependency containment, the integer profile (`-dM -E`), and the production-token digest (with and without `CRUST_ANALYSIS`). | `translation.py:243-374, 460-576` | **Partial.** An in-process `buildASTFromCodeWithArgs` with fixed flags and an in-memory file system holding project headers. No system or resource headers, no target configuration, no token digest, no dependency record. |
| 3 | **Contract extraction and validation.** A 64 KiB limit, duplicate-key rejection, and `function_effects.normalize` (standalone `permissions/effects/entry` into `consumed_record` and similar). | `check.py:349-351`, `function_effects.py` (87 lines) | **Mostly.** `bindContracts` (`lowering.hpp:279-639`) parses and binds every configured row, **but only with a selected function name**. The frontend passes none, so configured rows fail with `CR904`. `normalize` has no native counterpart. |
| 4 | **Configured lowering.** One selected definition, `bindContracts(…, name)`, the scalar-signature width, `receiverBody` or `body`/`localBodies`, then `checkInstructionForms`. It emits the IR and the trust keys. | `audit.cpp:428-522` (plugin, `CRUST_CONFIGURED_LOWER`), built on `lowering.hpp` | **Present in C++ but unreachable from `crust`.** The frontend lowers annotated functions only, never sets `scalarSignatureBits`/`configured`, and calls `verify` directly. |
| 5 | **Native kernel invocation.** It runs `crust-ir` on the IR and requires `native-invocation-checked`. | `check.py:424-428` | **Full.** `crust_kernel` is linked into `crust`, with the `verify`, `checkInstructionForms`, `compose` and `dump` APIs. |
| 6 | **Independent source correspondence.** These modules check, against a separately obtained JSON AST and separate layout probes, that the emitted graph is the source's: <br>• `allocator_correspondence` (1,176 lines): a path-enumerated event bijection, record and owned members, factory exits and provider entries, the alignment premise; <br>• `record_members` (172); <br>• `entry_premises` (127): lowering's E1–E7 keys equal the contract's; <br>• `typed_memory_correspondence` (824); <br>• `standalone_correspondence` (294); <br>• `composition_correspondence` (137): composition binding, test-only today. | Python | **None** (N3) |
| 7 | **Receipt generation.** `status`, `ownership`, `witness`, `contract_binding`, `source_correspondence`, `lowering{ir,trust}`, `requires`/`ensures` (the E1–E7 text), `evidence_class`, `dependencies`, `profile`, `audit_sha256`, `contracts_sha256`, `production_analysis_tokens_sha256` | `check.py:361-477` | **Partial.** The frontend emits `llvm::json` rows and inventories: function, status, trust, code, `entry_contract`, `ir`, profile and target. It has no dependencies, contract or token digests, witness, or correspondence fields. |
| 8 | **Error classification.** `rejected` comes only from a `Violation` (exit 1). `unsupported` (exit 2) covers admission refusals plus `failure: infrastructure` or `failure: internal`. | `check.py:597-611` (N0) | **Partial.** `CR9xx` maps to unsupported, other codes to rejected; there are no failure classes. |
| 9 | **Mandatory Lean replay.** `witness.replay_invocation`: the Lean model cache, then `lean --run Run.lean invocation` must accept, and the receipt records the model, engine and graph. | `check.py:338`, `witness.py`, `lean_model.py` | **None.** It is external by design. |

## 2. Proposed native driver (smallest coherent architecture)

A new subcommand of the existing executable:

```text
crust verify --function NAME --contracts FILE.json [-I DIR]... [-D NAME[=V]]... [--system DIR]...
             [--target TRIPLE] [--cflag FLAG]... SOURCE.c
crust compose --producer NAME --consumer NAME --contracts FILE.json ... SOURCE.c     (abstract; see §3)
```

| Component | Implementation | Reuse |
|---|---|---|
| Configuration | A C++ port of the `configuration_flags` whitelist and of the route gates | New, small |
| Compilation | In-process Clang with exactly the qualified profile flags and the configured include and system directories, over an in-memory snapshot. Each dependency's SHA-256 is recorded. The token digest is computed in process: preprocess with and without `CRUST_ANALYSIS` and require equal tokens. | Extends `frontend.cpp` |
| Contracts | A C++ port of `function_effects.normalize`, then `bindContracts(ctx, file, effects, NAME)` | `bindContracts` as is |
| Configured lowering | **Move the plugin's configured block (`audit.cpp:428-522`) into one shared function** (for example `lowerConfigured(ctx, contracts, name)` in `lowering.hpp`), called by both the plugin and `crust verify`. One implementation means the native route and the qualified Python route cannot diverge in lowering. | Existing code, moved |
| Kernel | In process: `checkInstructionForms`, then `verify`, which gives `native-invocation-checked`; `compose` for composition | As is |
| Receipt | `llvm::json`, carrying the same identity fields as the Python receipt (function, source and dependency digests, profile, contracts digest, tokens digest, lowering `ir` and `trust`). The `requires`/`ensures` text is rendered natively, including the E1–E7 text: the rendering part of `entry_premises`. | `frontend.cpp` JSON |
| Errors | `rejected` (exit 1) only for a kernel rejection. `unsupported` (exit 2) for admission refusals, with `failure: infrastructure` or `failure: internal` for setup and unexpected failures (the N0 rules). | Port |
| Lean | Not invoked. Lean stays the reference in qualification. | — |

**Estimated size.** About 1,200–1,500 lines of C++:

- configuration and compilation: about 600;
- normalisation: about 120;
- the shared lowering function: mostly moved code;
- receipt and E1–E7 rendering: about 300;
- errors: about 50.

## 3. What N2 delivers, and what requires N3

| Capability | N2 | N3 |
|---|---|---|
| Native lowering, kernel judgment and receipt, for allocator-instance providers, factories and consumed-record providers | **Yes** | — |
| Identical IR and verdict to the qualified Python route on every fixture and production function (differential) | **Yes**, as qualification | — |
| Native composition of two functions in one translation unit | **Abstract only**: `crust::compose` on the two lowered graphs | Source binding: same configured translation unit and declaration, and member ordinals. This is the `composition_correspondence` checks done independently. |
| Independent source correspondence (event bijection, layouts by separate probes, E1–E7 key equality, alignment premise against the declared contract) | **No.** The receipt states `source_correspondence: "not performed (requires N3)"`. | **Yes.** A separate C++ checker over a **separately parsed AST** under the same pinned Clang, never reusing the lowering, its member mappings or its interpretation. Shared trusted dependencies: Clang's parser and the pinned configuration. |
| Status counting as qualified production verification | **No.** Proposed: a distinct status (for example `native_checked_uncorresponded`) that no evidence inventory counts | **Yes**, once N3 is qualified and N4 runs it with no Python or Lean installed |
| Lean replay | Not part of ordinary verification | Unchanged. It remains in the qualification inventory per the current evidence policy. |

## 4. Qualification for N2

- **Differential against the qualified route.** For every configured fixture
  (D3a, exported records, consumed records, composition) and for the four
  production-function receipts:
  - the native `crust verify` IR must be byte-identical to the plugin route's;
  - the trust keys must be equal;
  - the kernel verdict must be equal;
  - the rejection or unsupported class must be equal.
- **Profile equality.** The native compile flags, header set and token digest
  equal the Python `Translation` profile. Cases that disagree, such as an
  unlisted header or a non-whitelisted flag, must be refused natively.
- **Error-class controls** (the N0 controls, natively). Infrastructure and
  internal failures are never `rejected`.
- **Receipt classification.** No N2 receipt is counted by any evidence
  inventory. Existing receipts are unchanged.

## 5. Dependencies and risks

- **Shared lowering refactor.** Moving `audit.cpp`'s configured block changes
  the plugin's source. The existing receipts are the regression for that: they
  must stay byte-identical.
- **In-process compilation versus a separate `clang` process.** The pinned
  driver identity (`--version`, the driver's SHA-256) becomes the linked
  `clang-cpp` library version.
  - The receipt profile must record the library, not a driver binary.
  - Whether that counts as the same pinned toolchain is a classification
    decision.
- **Contract normalisation.** The C++ port must agree exactly with
  `function_effects.normalize`. Checked differentially on every contract file.
- **Not in N2:**
  - the typed-memory, inspection and standalone routes (other modules,
    `typed_memory_correspondence` among them);
  - local-call, provider-certificate and arithmetic Lean replays.

**Decisions needed before implementation.**

1. The N2 status name and its exclusion from evidence inventories.
2. Whether the in-process `clang-cpp` library counts as the pinned toolchain
   identity.
3. The N2 scope: the three configured routes plus abstract composition only,
   as proposed.
