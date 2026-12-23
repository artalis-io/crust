# L0 receipt and build review · 23 December 2026

**Automatic byte reproduction remains open.** Raw receipt lookup now reaches the private compiler and rejects mismatched bytes. A separate serialization experiment accounts for all three recorded ResourceCFG digests. The experiment is outside the verifier, cache, CI acceptance path and reproduction utility.

## Already published

The remote qualify-allocator-instances branch and local typed-records-d1 were at f7e30c45b0d806ea44c806d99f9c74572bd8dfaf. All four commits verify with signing key F0F8DBD206844EC1. The existing boundaries are sufficient for review.

| Commit | Contents |
| --- | --- |
| f749d75 | Scalar implementation, conditional readers and scalar release |
| 2ed15b7 | Read-only E13 assessment |
| 8e3d286 | L0 feasibility, simulation and cut evidence |
| f7e30c4 | Integrated native and Lean L0, qualification and rebuild evidence |

[Git object comparison](../../ci/evidence/reproduction-2026-12-23/published.json) checked the original manifests. All 3,550 combined inputs matched the final commit. At the scalar commit 3,491 of 3,526 scalar snapshot files matched, including every scalar executable and test input. The missing 35 were 34 L0 evidence and documentation files and formal/lean/L0Loop.lean. They were published in the later L0 commits. L0Loop was outside the scalar release's compiled roots. No scalar implementation discrepancy was found. Keep the original manifests for exact reconstruction.

The [release review](scalar-l0-release.md) records separate 126/126 and 128/128 Darwin runs. The 24 focused scalar checks include the three readers. The combined inventory adds 21 synthetic scalar checks and 36 L0 checks as two release entries. E13 remains one of 14 reported premises per reader, undischarged at all 14 identified sites. No change to 0/52, the separate corrected track, the six new statements or the 123 historical statements. L0 covers the one doubling profile with need ≤ SIZE_MAX / 2, no wrapping and finite normal-return coverage. Unsupported extra early returns remain refused. No termination, caller, C compiler or native implementation proof is implied.

## Lookup and qualification

[Utility](../../src/contracts/lean_model.py) and [usage](../lean-model-cache.md#raw-l0-reference-receipts). The original L0 envelope lacks an authenticated receipt-to-model link. Checking the module name alone would accept a swap between genuine builds. The correction pins the complete parsed identity of the two published production receipts and one synthetic receipt. A new receipt requires an independent canonical pin. This is a conservative restriction on reproduction only. The original signed inputs, companions and failed raw lookup were retained.

* [19 focused controls](../../ci/evidence/reproduction-2026-12-23/controls.txt), [two explicit pin checks](../../ci/evidence/reproduction-2026-12-23/pin-controls.txt), [120 cache checks](../../ci/evidence/reproduction-2026-12-23/cache.txt) and [two static checks](../../ci/evidence/reproduction-2026-12-23/static.json) passed.
* The [raw private rebuild](../../ci/evidence/reproduction-2026-12-23/raw.json) exited 1 with matching model key, module sources and toolchain. ResourceCFG.olean alone differed. The focused runner independently saw a mismatch and checked the nonzero exit. These are refusal results.
* Run `python3 tests/contracts/lean_model/l0_receipts.py --lean "$LEAN"` and `python3 tests/contracts/lean_model/cache.py --lean "$LEAN"` on the compatible pinned toolchain. These tests are separate from the two historical release inventories.

## What varied

The retained focused artifact and an existing byte match for the private rebuild were available. The release's private model directory was discarded after qualification. Its original receipt and pinned model manifest both record the same digest. The table uses abbreviated identifiers. See [all diagnostic hashes](../../ci/evidence/reproduction-2026-12-23/serialization.sha256) for full values.

| Historical ResourceCFG.olean | SHA-256 prefix | Diagnostic case | Equations using scope 347952 in place of 347919 |
| --- | --- | ---: | --- |
| Focused | 0833b955 | 0 | none |
| Combined release | d694a34e | 60 | 5, 7, 8, 9 |
| Private rebuild | cb9fb20b | 1 | 3 |

Lean 4.19.0 on Darwin arm64. [Eight controlled builds](../../ci/evidence/reproduction-2026-12-23/runs.txt) used [staged sources and compiler](../../ci/evidence/reproduction-2026-12-23/build-inputs.sha256), fixed executable, command and minimal environment as shown in [repeat.sh](../../ci/evidence/reproduction-2026-12-23/repeat.sh). Ownership.olean matched across both paths. Two defaults in the same path differed. A different working directory, output and TMPDIR also produced a variant. Two -j1 runs differed. The -j4 run gave another variant. Across those builds [declaration comparisons](../../ci/evidence/reproduction-2026-12-23/decl-comparison.txt) localized expression differences to generated binder names on splitEmbedded equations. No path change is necessary to observe the effect.

Two -j1 -DElab.async=false builds agreed with each other. That setting also changed the declaration inventory from 25,134 to 24,878, so positional comparisons across those configurations are uninformative. Neither flag was adopted. The evidence implicates asynchronous elaboration and fresh-name allocation. The precise scheduling mechanism remains unresolved. Two matches cannot establish deterministic compilation.

### Diagnostic serialization

[Parts.lean](../../ci/evidence/reproduction-2026-12-23/Parts.lean) separated constants from environment extensions. [Extension bytes matched](../../ci/evidence/reproduction-2026-12-23/parts.sha256) between the retained focused and rebuild variants. The constants differed. [Compare.lean](../../ci/evidence/reproduction-2026-12-23/Compare.lean) compared name order, auxiliary names, levels, safety, types and values including opaque bodies. [Equation.lean](../../ci/evidence/reproduction-2026-12-23/Equation.lean) exposed the fresh heq binder identifiers in generated theorem types. In the pinned compiler, Lean/Elab/PreDefinition/Structural/Eqns.lean generates structural equation theorems and Lean/Meta/Tactic/Split.lean creates fresh heq names.

To test whether those differences alone account for the original digests, [Serialization.lean](../../ci/evidence/reproduction-2026-12-23/Serialization.lean) used existing compiler-produced declarations from the focused module and controlled builds 3 and 8. Six independent selections correspond to eq_3, eq_4, eq_5, eq_7, eq_8 and eq_9 in low-to-high bit order. All 64 selections were serialized as inert temporary files outside the cache. Cases 0 and 1 also matched the retained files by cmp. Case 60 matched the archived release digest exactly. [Its diagnostic comparison](../../ci/evidence/reproduction-2026-12-23/release-diagnostic.txt) shows four binder name changes across 25,134 declarations and no observed change to definition values. This is an attribution of the historical hash using diagnostic data. The original release binary was unavailable for a direct cmp. None of these temporary files was used to verify a receipt or loaded as a model for verification. The files were discarded after recording their hashes.

The observed differences are serialized names of bound variables in generated theorem types. No change was observed in executable definition bodies. This gives no general equivalence proof. Preserve exact byte refusal, avoid normalization and require separate review of any compiler configuration or identity change.

## Next formal review

The [L1 design](l1-cut-proposal.md) identifies obligations for current ownership, histories, installation, framing and byte contents. No L1 executable semantics were added.

## Hosted qualification

[GitHub Actions 51275178456](https://github.com/artalis-io/crust/actions/runs/51275178456) completed successfully at f7e30c45. The [five Linux jobs](../../ci/evidence/reproduction-2026-12-23/hosted.json) covered static, kernel, frontend, formal and standalone checks. The workflow includes the Lean execution-mode differential. The two platform entries for scalar fields and L0 doubling require Darwin. The Linux result covers the published revision only. The local utility changes and L1 proposal postdate that revision.
