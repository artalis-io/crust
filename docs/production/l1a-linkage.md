# L1a review checkpoint · 23 December 2026

**The seven-block specialization admits an inductive cut.** The proof checks a fixed Lean ResourceCFG.Program with production transition and arithmetic functions. It covers finite normal returns for an instrumented segment relation. Full provider acceptance, native decisions and source correspondence remain open. No production function gains a verification result.

The [exact declarations and dependencies](../../ci/evidence/l1a-linkage-2026-12-23/statements.txt) accompany the [local replay](../../ci/evidence/l1a-linkage-2026-12-23/replay.txt). Of 73 new theorems, two use propext and 71 use propext and Quot.sound. The [preceding gate](l1-feasibility.md) supplies 58 L1 and 129 earlier statements. The replay compares their printed statements and axiom dependencies before checking this extension. No production model, compiler flag, exploration limit, receipt or benchmark was changed.

## What acceptance means

* [Segment](../../ci/evidence/l1a-linkage-2026-12-23/Segment.lean) defines a **projection** with a 32-byte root, four members and one exclusive live child. The layout is synthetic. The first entryStarts state gets the explicit E5 fact 1 ≤ capacity in facts slot 12. Valid supplies positivity and E6 binds capacity to requested extent. The packet does not establish caller premises.
* PC 0 loads length and capacity and checks count against SIZE_MAX minus length. PC 1 computes the checked sum and tests space. PC 2 guards doubling. PC 3 doubles and calls resizeChild. PC 4 installs the replacement and stores capacity before returning to PC 1. PC 5 copies, stores length and returns zero. PC 6 returns minus one for addition overflow, excessive capacity or NULL. The stored expressions reuse immutable length and count across growth. Frontend review must justify register reuse against the actual repeated C loads and final addition.
* [Reduce](../../ci/evidence/l1a-linkage-2026-12-23/Reduce.lean) proves part0–part10 and admitted by kernel reduction with the existing rangeReduction lemma. The segment checks the exact target lists from allNextPoints, both cut stores, literal exits, evaluateEffects, borrowedExit, identities, fields and prefix bounds. The elaborator unfolds definitions for reduction. Kernel checking establishes each equality. [Contexts](../../ci/evidence/l1a-linkage-2026-12-23/Contexts.lean) computes nine pathContext equalities. [Valuation](../../ci/evidence/l1a-linkage-2026-12-23/Valuation.lean) proves every applicable concrete valuation satisfies the corresponding rows. No entailment monotonicity assumption is used.
* [Link](../../ci/evidence/l1a-linkage-2026-12-23/Link.lean) defines accept as exact typed packet equality and segment success. Only edge 4 → 1 is cut. Length 4 and input length 8 are stable. Checked result 17 becomes current capacity 5. Scratch slots 7, 15, 16 and 17 must be vacant on the reopened head. The head is a fresh symbolic template, with its own path facts. Carry relates values across the boundary. This does not give permission to overwrite an occupied slot.
* Visits composes checked segments by induction. covered and visits_reach connect every finite growth count in both directions. exit_iff recovers each concrete guard from the actual symbolic rows. correspondence gives Run iff L1.Returns for accepted packets under PhysicalR5, DisjointResults, Valid, generation zero and Apart. sound derives Post, the linked history, exact doubled capacity, unchanged frame and preserved pre-copy bytes. Raw execution past the back edge still refuses, as proved by uncut. Termination is outside the result.
* [Closure](../../ci/evidence/l1a-linkage-2026-12-23/Closure.lean) proves entry_link and reopen. At visit n the incoming symbolic child denotes ticket n. The success point's created 0 and the next head's incoming child denote ticket (n+1). The old ticket enters past even at an unchanged numerical address. Linked joins this projection to Chain and Tracks. preserved uses cut_prefix for the accumulated bounds. The history projection does not prove a general renaming of all cells in an arbitrary execution store.

## Bytes and external conditions

The only target is the separately [corrected hdr_append property](../../tests/ownership_adoption/generality/corrections.json) at Keel ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278, http_response.c lines 175–191. Preserve the entry logical prefix on both outcomes. Success appends exactly the input slice. Failure preserves logical length and may leave a larger allocation. The original rollback clause stays false and the frozen result stays 0/52.

PhysicalR5 is external. project_r5 and r5_transfer use only the common extent guaranteed by the allocator. Logical bytes are tracked separately from address, lifetime, capacity and initialized extent. SourceLoan models live readable observations at each generation, a fixed initialized slice and separation from the projected root. Apart and DisjointResults cover child separation. physical_run requires that loan and a matching pre-copy destination observation to derive slice, length, suffix and postcondition equalities for splice. This is a relational copy model. Root placement, continuing permission and absence of intervening writes still need source-bound evidence. The logical Run uses a frozen frame snapshot throughout.

| [Witnesses](../../ci/evidence/l1a-linkage-2026-12-23/Witness.lean) and Closure | Result |
| --- | --- |
| zero_run, one_run, many_run, live_example | Zero, one and two successful growths. Two growths yield [42,10,11,12] with child created 1. |
| null_run, no_stale | One success at address 100 followed by failure keeps [42] and capacity 2 with a different lifetime. |
| corrupt_counterexample, corrupt_rejected | A noncompliant allocator can change 42 to 99 despite initialization and graph admission. PhysicalR5, Carry and Post fail. |
| wrong_copy, missing_source, expired | Reject wrong appended bytes, a missing source declaration and an expired final read. |
| wrong_frame, false_invariant, failed_preservation | Reject changed allocator instance, unjustified room at entry and a stale capacity at the back edge. |
| misplaced, missing_failure, missing_r5, stale_slot | Reject the wrong cut, a success-only successor list, missing prefix declaration and omitted scratch symbol. |

## Next review boundaries

All estimates are engineering days after authorization. Each increment should add a separate decision or refinement theorem and keep existing statements unchanged.

| Increment | Definitions and proof boundary | Days |
| --- | --- | ---: |
| Content | Bind entry prefix and source slice certificates to copyObligations, copyTransition and dischargePrefix. Connect copy_sound, checked_copy and physical_run to actual source, length and destination identities. | 2–3 |
| Resource cut | Prove complete cell, dependent fact, invocation and history rebasing at entryStarts, frameTargets, resizeChildStores and storeValueBookkeeping. Lift resizeChild_outcomes, resizeChild_failure_preserves, entry_link and reopen to configured stores. | 2–3 |
| Lean acceptance | Add a bounded provider decision beside providerAccepted. Check interfaceFootprintOk, every entry, allNextPoints and borrowedExit. Derive correspondence and sound for the parsed packet. Keep verify, L0Accept.sound and uncut_refuses intact. | 1–2 |
| Native | Bind the same packet independently in src/kernel/reader.cpp and kernel.cpp across ResizeChild, CopyBytes and return handling. Differentially test admitted and corrupted packets against Lean. | 1–2 |
| Frontend and correspondence | Extend lowering.hpp around resizeInto and memcpyDeclaration. Independently check layout, exclusive root, guard order, sizes, result scopes, both stores, cut, copy and exits in allocator_correspondence.py and correspondence.cpp. Preserve direct receiver guarantees. | 3–4 |
| Adoption | Recheck the Keel pin, source hashes and corrected track. Qualify adverse cases, historical receipts, native/reference agreement and release inventory. | 2–3 |

Total **11–17 working days** plus release and hosted queue time. No transition redesign was needed for this projection. If complete store linkage cannot preserve the current operations, return for design review before extending them.

## Replay

From the repository root with the retained focused model cache selected, run
`python3 ci/evidence/l1a-linkage-2026-12-23/check.py /absolute/path/to/lean /path/to/keel`.
The script checks the focused L0 model key and artifact bytes and builds review modules in a fresh directory. This does not establish automatic byte-identical reproduction. The hosted feasibility job covers the signed baseline only.
