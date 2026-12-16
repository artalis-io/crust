# M1 direct modular contract application: results (for review)

Proposal: revision 3 (`675603a`), accepted. Baseline: the corrected E1 admission (`3a17bd6`).
Status: implemented in five increments, each qualified before the next; **not committed, not pushed** (returned for review). Nothing is
merged or tagged. M1 is infrastructure: no production coverage is promoted.

## 1. What M1 adds

- **One application engine, two resolutions.** `applicationAdmitted` holds every admission check that does not
  depend on how the target was found. `dispatchAdmitted` is unchanged in definition and proved equal to
  `indirectResolves ∧ applicationAdmitted` (`dispatchAdmitted_eq`). A direct call (`Term.call`) is admitted by
  `callAdmitted = directResolves ∧ applicationAdmitted`; it shares `dispatchStores`, `dispatchFacts` and
  `dispatchHistory`. `callLocal` and the flat `decodeCaller` are untouched.
- **Kernel and Lean.** The graph form `call RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO`; direct targets as
  `provider ID direct`; nested embedding to depth 3 below the caller, at most 16 embedded graph occurrences, at most
  4 MiB of text (`decodeCallerAt`, `decodeCallerNested`).
- **Source.** The contract key `calls: [{id, function, linkage, source_sha256, graph_sha256, contract_sha256,
  argument}]` in both normalizers. The lowering emits `call` for a call whose canonical callee is a pinned direct
  target and whose first argument is the access path's value at the declared level. Both correspondence checkers
  pair source and graph `call` events independently, with identical traces.
- **Routes (native and Python, independently).**
  - The dependency tree is built from the contracts before any dependency is verified. Each node's identity is its
    unit's content digest, its function and its linkage. Cycles, an id naming two functions, missing units, and the
    depth and occurrence limits are refused at this point.
  - Each callee is verified in its own unit, with its own subtree's units only.
  - Binding has 9 checks, with the callee type in place of a slot's, plus 3 composition checks: the same record,
    the caller's path from the call's level, and every callee write declared by the caller.
  - Every premise is accounted for (§4). The callee's verified kernel graph is embedded, carrying its own
    dependencies.
  - Receipts gain `kernel_ir` and `dependency_tree`.

## 2. Formal results

- **Theorem preservation.**
  - All 668 pre-M1 theorem statements are identical in source text to `3a17bd6`.
  - Elaborated `#check` output: 583 of 584 audited declarations print identically. The exception,
    `nullable_failure_discharges`, has an unchanged statement, but the elaborator's expansion of its structure
    update now lists the new `directTargets` field. Its meaning is unchanged.
  - Increments 3 to 5 changed no theorem: their `#check` and axiom outputs are identical to increment 2's. Those
    increments changed only the CLI `main` and `decodeCallerCLI`.
  - `dispatchAdmitted`'s definition and every theorem statement are preserved. The L3 soundness chain is
    unchanged; `dispatch_summary_sound` is re-proved through `application_summary_sound` with its statement
    unchanged.
- **Axioms.** Every previously audited axiom set is unchanged, including the 77 historical `Classical.choice`
  uses. The 16 new theorems use `propext` and `Quot.sound` only. No new trusted internal proof conditions.
- **New theorems (16):**
  - Increment 1: `dispatchAdmitted_iff`, `dispatchAdmitted_eq`, `applicationAdmitted_bridge`,
    `application_summary_sound`.
  - Increment 2: `decodeCallerAt_base`, `_wf`, `_layout`, `_target`; `call_summary_sound`,
    `callAdmitted_application`, `applicationAdmitted_layout`, `application_sizeBits`, `call_decoded_sound`,
    `call_closed_sound`, `dispatch_decoded_nested_sound`, `dispatch_closed_nested_sound`.
- **Inductive soundness over depth.**
  - `decodeCallerAt_target`: every target of a program decoded at depth d+1 is `summaryOf` of a program decoded
    at depth d, whose root is premised non-null.
  - `call_closed_sound` and `dispatch_closed_nested_sound`: at a reachable application point of a program decoded
    at d+1, the step's soundness holds through a callee decoded at d.
  - At d = 0 the callee is a leaf (`decodeFunctionGraph`), which closes the induction. There is no fixed point,
    caching or recursive contract.
- **Non-vacuity.**
  - **Kernel (`decide` only; `formal/lean/M1Witness.lean`):**
    - flat: `w_call_resolves`, `w_call_admitted`, `w_call_successors`, `w_call_needs_direct`;
    - nested (`Nested.*`): a depth-1 callee that dispatches completion itself, directly called from a depth-0
      caller. `n_summary` proves the caller's target is `summaryOf` of the callee. `n_admitted` and
      `n_inner_admitted` prove both applications are admitted. `w_returns` builds the callee's `Returns`
      derivation through its own dispatch. `w_nested_call_sound` is `call_summary_sound` with every hypothesis
      discharged in the kernel.
  - **Evaluated (`NonVacuity.lean`, the interpreter):** on the actual decoded chain (`nested_f.kernel.ir`, which
    is byte-identical to both routes' f kernel graph), at every level:
    - f's call of h, h's call of g, and g's dispatch to `feed_impl`;
    - at each one, `summaryOf P = S`, the admission, and every internal hypothesis hold for every provider return;
    - each applicable class is covered;
    - h's returns at f's call site pass through g's summary;
    - this covers 73 provider returns across the chain, and also the g′ variant.

## 3. Qualification

| Gate | Sources | Result |
|---|---|---|
| 1 (increment 1) | frozen, 0 changed | `#check` 584 identical, axioms unchanged, graphs 45/45, non-vacuity |
| 2 (increment 2) | frozen, 0 changed | statements and axioms as in §2, graphs 54/54, non-vacuity with M1 witnesses, ctest 2/2 |
| 3 (increment 3) | frozen, 0 changed, 695 s | direct calls 26/26; dispatch-source 65/65 + 18/18; E2 14/14; production 25/25, 31/31, 34/34 |
| 4 (increment 4) | frozen, 0 changed, 3756 s | statements and axioms identical to gate 2; graphs 56/56; non-vacuity (nested kernel and evaluated); nested 73/73; direct calls 26/26; dispatch-source 65/65 + 18/18; E2 14/14; production 25/25, 31/31, 34/34; ctest 2/2 |
| 5 (release tier) | immutable snapshot of the working tree; artifacts, sources, manifest and pins unchanged | **117/117 passed** in 16 060 s (`ci/release-pinned.sh`, release Lean, the 60 s replay limit unchanged) |

New registered checks: 116, `platform/direct-calls`; 117, `platform/direct-calls-nested` (inventory 117).

**A failed release run, recorded separately (`ci/evidence/m1-2026-12-16/failed/release-run1/`).** The first complete
run was valid (artifacts, sources, manifest and pins unchanged, 16 503 s) but **failed, 115/117**:
- `static/arithmetic-inventory`: a genuine omission. The new `call` wire directive had no classification row in
  `docs/arithmetic-consumers.md`. The row was added; the check passes.
- `platform/dispatch-source`, the case "E2: two declared member writes, then the dispatch": the reference route's
  Lean replay exceeded the 60 s limit and reported `unsupported`.
  - This is not an M1 regression. The same replay (`e2-replay.kernel.ir`) takes 32.4–33.7 s on the pre-M1 model and
    32.3–32.8 s on the M1 model (two runs each), so the timeout came from concurrent load.
  - The limit was kept. The case passed in gates 3 and 4 and in the second run.

The failed run is not counted. The only change between the two runs is the documentation row; there is margin risk
for this case under load (about 33 s against 60 s).

The release snapshot predates this document, the evidence archive and the inventory paragraph in
`docs/qualification.md`. Those documentation-only files were written after the run.

**Nested genuineness (proposal §8), each checked by `nested.py`:**
1. g and h are verified as their own functions by both routes and pinned by their callers' contracts.
2. f's graph holds one `call` and nothing else. Its kernel graph embeds h's verified kernel graph byte for byte;
   h's embeds g's; g's holds one dispatch and embeds `feed_impl`'s.
3. Outcomes follow the summaries:
   - g′ removes the replaced-child class at g, through h's call site at h, and in f's return states (native equals
     Lean in each);
   - g′'s unit under g's pin is refused at h's binding;
   - g′ under its own pin re-qualifies h and changes f's receipt.
4. f's receipt holds the dependency tree f(0) h(1) g(2) feed_impl(3), with pins and definition identity,
   identical in both routes.
5. The propagated premises appear in f's receipt with provenance (§4).

## 4. Premise composition

For each callee premise, the route records a disposition and a reason:
- **E1–E12:** discharged by admission (`entryMatchesEntry`, `closureAt`, `permissionOk`, `interfaceClosure`).
- **P0–P2:** discharged by composition (the caller's P at the composed level).
- **I1, N1, T1:** discharged by the caller's own I1, N1, T1.
- **Identical allocator rows:** subsumed.
- **W and C rows:** propagated, keeping their trusted wording, with `[inherited via the direct call of X (target
  N) at access-path level k; instantiated key Wk]`. Provenance chains through levels: g's W cut reaches f as
  `… [inherited via … g …] [inherited via … h …]`.
- **Callee input premises (byte source, size):** propagated with provenance, not discharged.
- **Anything else:** refuses the call.

In f, every premise of h's receipt is accounted for exactly once, and no propagated row reads as established.

## 5. Deviations from the proposal (for decision)

1. **Composition and premise accounting live in the routes, not the correspondence checkers.** Unit scoping
   removes the callee's row from the caller's correspondence run, so the checkers cannot see it. Both routes
   implement both independently, and their outputs are compared for equality.
2. **`decodeCallerNested_flat` is not proved.** The CLI selects the nested decoder only for texts with M1 forms
   (`m1Markers`); every other text uses the unchanged `decodeCaller`.
3. **Native input limit.** The native reader's existing 1 MiB whole-input cap is stricter than Lean's 4 MiB, and
   it refuses blank lines. Texts between 1 and 4 MiB are refused natively and may be accepted by Lean.
   `decodeCallerCLI` now refuses texts over 4 MiB before scanning: `m1Markers`' scan of a 4 MiB text did not finish
   within an hour.
4. **The g′ variant removes g's dispatch** instead of adding a literal return. An added literal return is absorbed
   by h's `< 0` test, so it would not change f's classes. Removing the dispatch changes the classes at g, at h and
   at f.
5. **The kernel nested witness avoids entry relations and inputs.** The relation entailment in `closureAt`
   (`discover`'s `Std.Range` loops) and `argumentOk` do not reduce under kernel `decide`.
   - The kernel witness therefore discharges `call_summary_sound` for the retained class through one nesting
     level.
   - Replaced and null classes, and the actual chain, are covered by evaluated evidence; the existing L3 kernel
     witnesses cover the per-class range theorems for dispatch.
   - `dispatchAdmitted_eq` is proved but not separately evaluated on `wP`/`wS`.
6. **When dependency limits are checked.** They are checked after the caller's own lowering and correspondence,
   but before any dependency is verified. "No verification performed" rests on two things:
   - code order and the refusal reason;
   - a boundary pair: the same structure at 16 occurrences passes the limit and proceeds to verification, while 17
     is refused first.
7. **Same-id self-recursion is refused earlier, at contract binding.** The binding does not let a function's
   `calls` name itself. Cycles through another id (re-pinned, other graph, other contract, the unit copied to
   another path) are refused by the cycle check.
8. **Definition identity uses the unit's content digest, not its path**, so a copy at another path is the same
   definition. Configuration is per run, not per node, so configuration-based evasion has no separate control.
9. **Controls not reproducible as stated:**
   - an unknown callee premise class: no current callee produces one; the refusal path exists in both routes;
   - a void callee's result tested: a C type error;
   - "C rendered as established": checked on wording.
10. **Receipt fields.** Every dispatch caller's receipt now also carries `kernel_ir` and `dependency_tree`. Existing
    digests are unchanged, and the production harnesses pass.

## 6. Runtime and effort

- Gate runtimes as in §3; release tier 16 060 s (the failed run 16 503 s).
- Synthetic chain: native f about 3 s; the Python route on f about 160 s, since each level re-verifies its callees.
- Effort: the M1 implementation started 2026-12-16 00:03, the E1 correction having preceded it from 2026-12-15
  21:50. The implementation and increment 4 gate finished at 06:20. The first release run ended 11:20 (failed). After the fix, the second ended 15:46, about 15.7 h wall clock from the implementation start, including about 9 h of release-tier runs.

## 7. Evidence

`ci/evidence/m1-2026-12-16/`:
- `release/`: the passing complete run (steps, report, log, manifests, fingerprints, pins, per-check results).
- `failed/release-run1/`: the failed run's steps, report, log, the case's record, and the replayed graph.
- `gates/gate1`–`gate4/`: the increment gates' logs, source hashes, statement and axiom audits.
