# CRust 2 • R0 and R1 review

**8/8 configured definitions, 8/8 signatures, 26/26 direct allocator sites represented. No verification attempted.** No ownership contracts were needed for ingestion. These observations leave the third exercise at 0/43 definitions, 0/41 bodies and 0/128 sites verified. The cross-file destructor has representation evidence only.

[Architecture, IR, trust and proof boundary](ARCHITECTURE.md) · [Lean interface](Boundary.lean) · [Inventory](evidence/index.json) · [Allocator map](evidence/sites.csv) · [Controls](evidence/controls.json) · [Timing](evidence/timing.json)

## Scope and evidence

The signed architectural review is [1c734e1](https://github.com/artalis-io/crust/commit/1c734e1f56c80628f74e5fabbf5d1a15381107c2). CRust 1 stays at executable baseline 062251d. This experiment is isolated in experiments/crust2 with no changes to production commands, CRust 1 admission, build, formal modules or verification routes. Production C and registration remain unchanged. The [registered protocol](../../docs/production/resource-generality-proposal/README.md) governs property interpretation. All eight records carry the original row, definition digest, claim digest and permissible additional premise codes. No new trusted premise was introduced.

| ID and complete record | Configured signature | Nodes | Blocks | Edges | Allocator sites | Unresolved calls or loops |
|---|---|---:|---:|---:|---:|---:|
| [1 miniz_compress](evidence/01.json) | int (KlCompress *, const char *, size_t, char **, size_t *, KlAllocator *) | 306 | 39 | 45 | 6 | 11 |
| [2 miniz_destroy](evidence/02.json) | void (KlCompress *) | 27 | 4 | 4 | 1 | 0 |
| [3 kl_compress_miniz_ctx_create](evidence/03.json) | KlCompressCtx *(int, KlAllocator *) | 67 | 13 | 17 | 1 | 0 |
| [4 kl_compress_miniz_ctx_destroy](evidence/04.json) | void (KlCompressCtx *) | 28 | 5 | 6 | 1 | 0 |
| [5 kl_compress_miniz_create](evidence/05.json) | KlCompress *(KlCompressCtx *, KlAllocator *) | 124 | 17 | 19 | 1 | 2 |
| [6 miniz_decompress_fn](evidence/06.json) | int (KlDecompress *, const char *, size_t, char **, size_t *, KlAllocator *) | 639 | 103 | 127 | 14 | 11 |
| [7 miniz_decomp_destroy](evidence/07.json) | void (KlDecompress *) | 27 | 4 | 4 | 1 | 0 |
| [8 kl_decompress_miniz_create](evidence/08.json) | KlDecompress *(KlCompressCtx *, KlAllocator *) | 114 | 16 | 18 | 1 | 2 |
| Total | | 1,332 | 201 | 240 | 26 | 26 |

[Compression unit](evidence/compress_miniz.unit.json) and [decompression unit](evidence/decompress_miniz.unit.json) preserve the archived Darwin arm64 invocations and 98 and 99 dependency entries including sources. The optimized Clang 22.1.8 configuration retains the fortification undefine and level-three define, miniz options, SDK 26.2, alignment 8 and pinned Keel ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278. This is the build-style syntax command from the third exercise, without the CRust 1 macro filter. Both passes check the original program, without claiming identity to every possible Keel build.

The 26 resource occurrences are eight candidate acquisitions and 18 releases. Separately, 24 other call occurrences and two loop constructs have conservative unknown effects. Checked memory builtins and nested object-size queries survive preprocessing. The latter are included as syntax without assuming a runtime call. A zero in the final column does not mean safe or ready to prove. All memory access, conversions, arithmetic, object designation and resource claims remain open.

## What was measured

* **Representation.** The independent traversal agreed on all eight bodies and statement successor sets. The statement graph preserves nested expression structure, including three short-circuit operators. All 26 direct occurrences match the signed line and operation inventory. No function-specific branches or templates were added. Two unrelated synthetic functions retained unknown effects for an indirect call and a foreign declaration with the same name as an allocator.
* **Controls.** Eight positive serialized replays, 105 corruption refusals and two synthetic checks passed. Controls include swapped branch order, missing edges or statements, result and width changes, member and layout changes, argument and role reversal, lost operations, erased uncertainty, changed lazy guards, replaced properties and a modified configuration with a recomputed unit digest. Two ingestions matched on all 12 deterministic observation files. This is a local replay with the same toolchain. Automatic byte-identical reproduction remains open and baseline byte-mismatch refusal is untouched.
* **Code.** Physical lines including comments and blanks are 178 C++ extraction, 162 Python orchestration and classification, 302 independent checking, 168 qualification and corruption harnesses, 11 shell, four JSON operation metadata and 97 Lean. That is 821 executable or harness lines plus the schema data and Lean interface. No copy of the resource engine. The checker intentionally repeats operator, call-role and flow classification using another traversal. The producer uses reverse continuations and the checker uses parents and siblings. Both use Clang, so shared parser defects remain possible.
* **Reuse.** R1 directly consumes prior configuration and registration records, header identities, allocator interface declarations and the pinned compiler. It reuses the evidence discipline and existing Lean toolchain. It calls zero CRust 1 resource transitions or qualified provider proofs. Candidate reuse and exact preconditions are listed in [R0](ARCHITECTURE.md). Absent proof linkage is a gate, not evidence that the kernel is already general enough.
* **Agent effort.** The development and measurement window was approximately 16 minutes from the initial workspace checks around 12:02 UTC through 12:18 UTC, excluding final write-up. This is a conservative wall-clock upper bound on agent work in that window including tool waits. No independent active-time counter or human-day conversion is available. Machine times overlap this window. Failed development probes included a Clang API mismatch, stalled Apple linker attempts, and unsized builtin placeholder queries in both extractor and ABI inspection. The successful experimental plugin used the installed LLVM linker. Only its build command changed. No production compiler flag changed.
* **Machine effort.** The final [timed run](evidence/timing.json) took 43.14 s wall, 8.59 s user and 1.67 s system. Build 21.53 s, Lean 3.35 s, ingestion 5.69 s, controls 5.93 s and repeat ingestion 6.52 s. The [run record](evidence/run.json) contains individual command identities and durations. Row checking and serialization accounted for 0.429 s combined within ingestion. These are diagnostics on this machine, without verification runtime.
* **Marginal adoption.** One registration filter selected the whole adapter. No per-function executable edits, ordinary contracts, annotations or provider proofs were needed for R1. Contract preparation, VC generation, resource verification and holdout adoption were outside scope. Their marginal engineering costs and verification runtimes are unmeasured.

## Recheck

From the repository root, validate the archive without requiring the original compiler.

```sh
(cd experiments/crust2 && shasum -c manifest.sha256)
```

For fresh ingestion, the exact recorded absolute Keel, generated alignment header, miniz, SDK and toolchain paths must still exist. The script expects the historical Git objects and Homebrew LLVM, libclang Python bindings, ld64.lld, Python 3.14 and the pinned Lean installation. Use a new destination. No CRust 1 build is needed.

```sh
python3.14 experiments/crust2/qualify.py /private/tmp/crust2-fresh-evidence
```

The program deliberately fails on a missing or changed snapshot. Scratch paths in the run log are historical. The plugin is rebuilt from source. Use only a trusted local build, since Clang loads it as native code. No portable reconfiguration or arbitrary packet import is claimed.

## Recommended next decisions

These are revised planning estimates in single-engineer working days. No later gate has begun.

| Stage | Estimate | Required decision evidence |
|---|---:|---|
| R2 | 7–11 | First spend 2–3 days testing the signed scalar and root-view bridge. Then derive obligations from reusable typed operations, cover entry and failure branches, prove adapter correspondence, check independent outcomes and reject omitted effects. Stop if existing semantics cannot support the relation without substantial redesign. |
| R3 | 7–12 | Attempt original Track A IDs 2, 3 and 4. Prove complete root release, concrete size and allocator identity, null handling, level clamping, failed acquisition, successful initialized export and cross-contract compatibility. Preserve all original caller obligations. No claim for unrelated codec wrappers. |
| R4 | 4–7 | Freeze executable, proof rules, toolchain, interpretation and evidence hashes before contract work on the decompression holdout. Attempt ID 7 with only ordinary bindings and contracts. Require the exact same destruction machinery as ID 2, no code changes, four complete original properties overall and paired qualification with corruption and historical replay controls. |

Remaining estimate **18–30 days**, subject to separate approvals. The increment over the proposed R2 low and high bounds reflects the signed-level and opaque designation bridge. Do not spend the remaining budget on additional profiles if the bridge fails. Preserve the 45-minute and single-revision holdout limits from the reviewed proposal. The later cross-subsystem exercise remains a separate decision.
