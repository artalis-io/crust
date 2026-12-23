# L0 cut and result linkage review

**Decision requested** — Review the one-carried-value cut before authorizing an executable implementation. This is a separate proof snapshot over the pinned model. No explorer, C lowering or loop syntax changed.

The [exact declarations and dependencies](../../ci/evidence/l0-general-2026-12-22/statements.txt) cover 28 additional theorems. The [replay](../../ci/evidence/l0-general-2026-12-22/replay.sh) takes an absolute Lean 4.19.0 path in `LEAN`, compiles in a fresh directory, and compares the historical 42 and 53 statements and dependency reports byte for byte. The new proofs use at most `propext` and `Quot.sound`. All modules live outside the product build.

## What closes

[Bridge.lean](../../ci/evidence/l0-general-2026-12-22/Bridge.lean) gives two results.

* `Cut.linkage` takes an admitted plan, an environment satisfying the actual entry context, and an arbitrary finite concrete cut run. It produces a symbolic execution linked at each back edge and at the terminal return, together with the history, invocation, frame, invariant and exit guarantees.
* `Cut.closed` removes the admission hypothesis for doubling. For any valid input, finite mathematical path with n back edges, history, invocation and starting visit, there exist a concrete run with exactly n back edges, its linked symbolic execution and its exit guarantees. The return is the mathematical final capacity and is at least the original need. [Grow.linked](../../ci/evidence/l0-general-2026-12-22/Grow.lean) also covers every such concrete run. `Grow.witnesses` realizes zero, one and three back edges with final value 8.

The closed instance starts after initialization in the intended `comp_tlsq_grow_cap` fragment. Capacity is unsigned 64-bit, need is between 0 and 2⁶³−1, and both use rank 4. No termination claim follows. Zero capacity with positive need can keep doubling forever.

## Meaning of admission

[Cut.lean](../../ci/evidence/l0-general-2026-12-22/Cut.lean) defines `Plan`, `Shape`, `Segment`, `Runs`, `Result`, `Rebind`, `Checked` and `Cert`. [Sound.lean](../../ci/evidence/l0-general-2026-12-22/Sound.lean) defines `Admitted` and proves coverage and induction.

1. Entry checks every invariant row with production `pathEntails`. Each active head must have a finite segment derivation. A node computes the concrete and symbolic lists with `allNextPoints`. Every concrete successor must have a matching symbolic successor with a continuation. A specialized literal can take one edge where the symbolic comparison takes two. Empty concrete successor lists cannot discharge a node.
2. The symbolic multiply uses the real `apply`, `executeInstruction` and `evaluateEffects`. The specialized concrete expression produces a checked definition. At the cut the unique result has the selected instruction, immediately preceding visit, invocation, PC and type. Each segment starts without pending definitions. No occupied slot is overwritten. A concrete back edge must make visit progress.
3. In the closed instance, local 2 refers to column 0 at entry and fresh column 5 at the back edge. Facts are in slot 4. Projection filters both changed columns, keeps the need bound, rebinds local 2 to column 0, clears the scratch slot and checks equality with the entire head store. Each lifted head row, including the range constraints, passes production search against the actual back-edge context. Row evaluation commutes with the substitution. Neither changing the context nor weakening an obligation is taken to preserve executable acceptance. The historical witness checker is absent from this argument.
4. `Read` uses production `localSymbol` and the current valuation. The same concrete instruction result is read before and after projection. At a terminal, the symbolic segment has one parameter bound to that current local. `evaluateOutcomeAt` must succeed with that exact value and produce the same result and PC as the literal specialization. This parameter is internal to the segment proof. It is never a new caller premise or the original capacity held fixed across iterations.
5. Every terminal, including an early return, must close its own PC-indexed goals. This profile returns the carried value. The separate historical [early-return fragment](../../ci/evidence/l0-link-2026-12-22/Endpoints.lean) checks distinct literal results and rejects a wrong early result. No arbitrary return expression is covered.
6. [Frame.lean](../../ci/evidence/l0-general-2026-12-22/Frame.lean) adds an isolation check for other extent locals. `framed` proves preservation of their symbolic bindings and denotations, and `grow_isolated` discharges that check. `need_unchanged` recovers the original need through local 3. General use of the local frame theorem requires isolation.

## Remaining boundary and estimate

A cut run is a composition of actual CFG segments with explicit re-entry. [uncut_refuses](../../ci/evidence/l0-link-2026-12-22/Boundary.lean) still rules out accepting the original uncut graph for any fuel. There is no general algorithm here that synthesizes a certificate from arbitrary C or accepts a cyclic graph. The abstract admission predicate requires proofs of the segment obligations. Only the closed instance discharges those obligations for this production-shaped loop. The specialization and cut parameter have to be implemented and checked in both routes before an executable acceptance theorem or a production result can be claimed.

After review, estimate 3–4 working days for cut admission, rebinding and return linkage in the executable model and kernel, 2–3 for source lowering and both correspondence checks, 1–2 for the scalar contracts and 1–2 for qualification. Total 7–11 working days, assuming one carried scalar and the same arithmetic profile. L1, corrected-property hdr_append and all resource-carrying loops remain deferred.
