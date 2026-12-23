# L1 formal feasibility · 23 December 2026

**Decision for review.** A logical prefix sequence suffices for the one-child growth loop. The scoped proof fits over existing M3–M5 operations without changing the product kernel or introducing general memory. Executable verification of hdr_append remains open. This gate establishes finite partial correctness for a specified relation, plus links to individual executable checks. It does not derive that relation from C or from acceptance of a complete graph.

## Evidence and boundary

The [replay](../../ci/evidence/l1-feasibility-2026-12-23/replay.txt) checked 58 new statements and all 123 prior loop statements plus six executable L0 statements and their axiom dependencies. Five new statements have no dependencies, 12 use propext, one uses Quot.sound and 40 use both. No new axioms or proof placeholders were used. The [complete Lean statements](../../ci/evidence/l1-feasibility-2026-12-23/statements.txt) give the quantifiers and hypotheses. The run used the exact retained **focused** L0 model with artifact digest 5c30b94c… and Lean 4.19.0. No automatic cross-build reproduction is claimed.

| Definitions and proofs | Main results |
| --- | --- |
| [L1.lean](../../ci/evidence/l1-feasibility-2026-12-23/L1.lean) | State, Step, Reach, Stop, Returns, Post, Head and Covers. See project_r5, successor, finite_heads, partial_correct, edge_link, checked_growth and later_failure. |
| [History.lean](../../ci/evidence/l1-feasibility-2026-12-23/History.lean) | Projected allocation history, installation, discharge and copy. See commit_edge, chain_sound, coverage, copy_refinement, finite_return and bad_trace. |
| [Review.lean](../../ci/evidence/l1-feasibility-2026-12-23/Review.lean) | Exact extent, cut_prefix, guarded_sum, branch_coverage, physical_exit and checked_copy. |
| [Audit.lean](../../ci/evidence/l1-feasibility-2026-12-23/Audit.lean) and [check.py](../../ci/evidence/l1-feasibility-2026-12-23/check.py) | Compiles in a fresh directory, checks source hashes and compares every printed statement and axiom dependency with the review record. |

Use the retained focused cache containing the pinned L0Accept entry. A different artifact digest must fail closed.

```sh
CRUST_LEAN_MODEL_CACHE="$FOCUSED_CACHE" python3 -B \
  ci/evidence/l1-feasibility-2026-12-23/check.py "$LEAN" "$KEEL_ALIGNMENT"
```

## Source and guarantees

The replay reads Git objects from Keel ee63966dcffc2f9392d22fb4d2d8f1f1cf8a3278. The translation unit, registered headers and body at src/protocols/http/http_response.c lines 175–191 match the [registration](../../tests/ownership_adoption/generality/registration.json). The [correction](../../tests/ownership_adoption/generality/corrections.json) names the same body, 83a6d9c4…, and retains the false original property. The following is the interpretation of the logical-content distinction in that separate registration.

Let L, C and P be entry logical length, requested capacity and entry bytes [0,L). Let S be the first n bytes of the stable source region. The admitted profile requires 64-bit size_t, an exclusive live direct record, a unique live child of the specified allocator with C > 0, L ≤ initialized ≤ C, and valid source access. E5 supplies positive extent for a live non-null child and E6 binds it to hdr_cap. Caller-supplied source validity, non-interference and non-overlap with the receiver and every child lifetime remain explicit. No evidence is inferred from const. Length is invariant inside the loop and changes only after copying.

| Pinned source | Finite return guarantee in the relation |
| --- | --- |
| 176, pre-loop sum guard | If n > SIZE_MAX − L, return −1 without growth. |
| 177–187, growth | After k successful replacements, the requested extent is C × 2^k. Each old lifetime is retired once. The replacement is owned through the current child, even at the same numerical address. |
| 179–184, excessive capacity or NULL | Return −1 with length L, content P and the **current** allocation and capacity. The current capacity is at least C. Earlier replacements stand. |
| 188–190, copy and increment | Return 0 with length L+n and initialized logical bytes P ++ S. Bytes after the copied interval in the current block are untouched by this copy. No promise covers the values of newly allocated indeterminate bytes. |

The old prefix is [0,L). Reading “first hdr_len bytes hold their entry contents” as referring to the final, longer length would generally be false and may refer beyond the entry allocation. The proof uses the entry-length interpretation, consistent with the separate append clause. No registration was edited or scored. The frozen result remains 0/52. There is no termination, rollback or allocation-preservation claim.

## What was proved

* The immutable frame carries the borrowed root, allocator, outside identities and input snapshot. The single child has an address, a lifetime named by generation, requested capacity, initialized lower bound and independent list of logical bytes. Its live identity at generation zero is incoming 1. Generation k+1 uses created k. Past lifetimes form a duplicate-free list that excludes the current one. The frame projection restricts other live identities to incoming names outside the child. Arbitrary heap aliases are outside scope.
* PhysicalR5 explicitly requires the per-call allocator law on old and new requested byte sequences. The contract is at include/keel/allocator.h lines 19–32. The external implementation must preserve the first min(old,new) bytes. project_r5 and r5_transfer derive preservation of P from that law and the logical-length bound. Fresh unobserved suffix bytes receive no validity claim. NULL leaving the current block intact and success ending its lifetime are the other published allocator outcomes used in the transition relation. The proof does not verify custom allocators.
* The read-only source is represented by its logical region and a readable extent. Apart and DisjointResults impose disjointness at entry and across replacements. Immutability during the call is a frame premise. Observation ties data to the actual prefix of a source sequence. copy_refinement and physical_exit prove the exact slice equalities for a splice into any matching destination. checked_copy obtains the end bound and source flags from ResourceCFG.copy_sound given concrete row and source bindings. The frontend must supply those bindings.
* L0 contributes Cut.checked_sound and Cut.result_unique. A checked current multiplication result must agree with the invocation and visit. A resource cut retains generation and capacity, hides the address and stronger initialized bounds, and re-establishes the resource relation. It never resets history. cut_prefix proves that all accumulated bound inequalities reduce to a single frozen length under the capacity invariant. Equality of byte contents has a separate proof.
* edge_link and failed_edge connect actual M3 store and history checks to fresh replacement, pending metadata, prefix transfer and unchanged failure history. History.lean executes the existing afterEdge, move, storeValueBookkeeping and dischargePrefix functions on a **history projection**. Its layout has no executable blocks. The temporary frame isolates bookkeeping for the two stores. finite_return supplies a matching history for every finite growth count and a postcondition for the same final child. Its marks are the resize bounds before the copy. The copy's stronger initialized range is proved separately. The projection omits unrelated store cells. A full store simulation and proof of source correspondence remain necessary.
* The success proof proceeds by induction on arbitrary finite paths. The loop test, two failure tests and guarded arithmetic are handled separately. No bound on traces, unrolling, additional exploration fuel, unchecked slot overwrite or executable L1 operation was introduced.

## Witnesses

The checked examples start with one logical byte 42 and capacity 1. The allocator model permits renewal at address 100. Its compliance and disjointness are proved for the examples.

| Witness | Observation |
| --- | --- |
| zero, one, multiple | Append zero, one or three bytes with zero, one or two successful growths. |
| exact_append, physical_witness | Length 4 and content [42,10,11,12] after replacing two lifetimes. |
| fail_after_growth, null_after_one, no_rollback | One success, then NULL. Capacity 2, length 1 and content [42]. A new lifetime occupies the same address. |
| initialized_is_insufficient, bad_trace | The corrupt variant retains initialization, capacity and current identity but changes 42 to 99. Failure then violates Post and R5. |

## Remaining implementation gate

The [frozen diagnostic](../../ci/evidence/scalar-fields-2026-12-22/rerun.json) is CR851 at the closed invocation. The existing direct receiver, byte_source, size and allocator_resize forms cover the target's signature. No wider provider family is proposed. Both source routes must bind the configured layout, exact unsigned promotions and guards, loop declaration scopes, one checked doubling, the designated allocator and sizes, the NULL edge, both ordered installation stores, the sole back edge, disjoint copy and checked length update. Preserve direct root provenance and reject a cut while replacement is pending.

The next gate must link the real store and current child to the projected history at every visit, justify symbol rebinding and prefix compression across all dependent cells, carry frame and retirement evidence, and prove that the accepted graph implies the relation for each concrete successor. A bounded content certificate can identify the entry prefix and source slice and record their concatenation. Existing prefixBounds alone cannot authorize exact bytes. Independent native and Lean decisions must check the same source-bound premises and copy effect. No general byte heap or change to allocator transition rules appears necessary for this profile. Stop for another review if full linkage requires either.

Estimated engineering effort after authorization, assuming the one-child projection is sufficient, is 4–6 working days for full executable-model linkage, 3–5 for checked native and Lean cut handling, 3–4 for both lowering and correspondence routes, and 2–3 for adversarial qualification, source attempts and release review. Total **12–18 working days**, plus release and hosted queue time. This estimate excludes general loops, lifecycle, E13 and multiple children.
