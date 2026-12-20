# Increment D: S1's combined conditional contract (results for review)

Status: accepted on 2026-12-20. S1 is promoted as one combined conditionally verified production API, under explicit conditional premises (`premises_discharged: false`).

## Outcome

The unmodified `kl_http_request_body_complete` (Keel `ee63966`) has a combined conditional contract:
- its two independently qualified alternatives, A (no connection, Q1) and B (a connection, P1, applying S2 by `call_nullable`);
- composed by two independent validators into one canonical combined receipt (`crust.alternatives.v1`);
- verdict `verified_under_conditional_premises`, with `premises_discharged: false`.

**Increment D added zero resource-transition semantics.** The native kernel and `ResourceCFG.lean` are unchanged since `db7dda9`.

## Formal composition (`formal/lean/Alternatives.lean`, parametric, imports nothing)

**Definitions:**
- `Function`: entry states, runs, and the returns relation;
- `Alternative`: condition, premises, guarantee, and `verified`;
- `Partition`;
- `combinedPremises` and `combinedGuarantee`: each part under its own condition, never as an unconditional conjunction.

**21 theorems, all depending on no axioms at all:**

| Group | Theorems |
|---|---|
| Soundness | `alternatives_sound` |
| Coverage | `alternatives_cover`: exactly one alternative, with its guarantee |
| Preservation of branch-specific premises and guarantees | `premises_under_A`, `premises_under_B`, `guarantee_under_A`, `guarantee_under_B` |
| The decidable null partition | `null_partition`, `s1_partition` |
| Kernel-checked instances in S1's shape (a connection pointer, two distinct readers) | `nonvacuous_A`, `nonvacuous_B` (non-vacuity for both alternatives), `leak_free` (no cross-alternative leakage), `no_identity` (no inferred allocation identity), `premises_not_discharged` (no implicit discharge), plus their supporting facts |

**The link to C executions is unchanged.** It is each alternative's own verification: two independent correspondence checkers, the per-graph theorems, and the alternative's premises. D adds no link and no trust.

## Combined receipt and independent validation

**Two validators, the same request format and the same checks.** The native `crust combine` (`src/frontend/combine.cpp`) re-verifies through the native route. The reference `src/contracts/combine.py` re-verifies through the reference route with Lean. Neither consumes the other's verdict. Each:

1. **Requires exactly two alternatives.**
2. **Requires qualified component receipts:** native verified; verified with trust; Lean accepted.
3. **Checks digest binding and freshness:**
   - each graph digest is the digest of its graph;
   - the unit digest is the current source's;
   - the native and reference receipts agree on graphs, premises and guarantees.
4. **Checks the same configured function:** name, linkage, unit, compiler and profile.
5. **Checks the same source-bound condition:** member, designation and accessor, with complementary polarity.
6. **Derives the program point independently from the source:** the function's first statement reads the value through the accessor, and the next statement tests it.
7. **Checks complete transitive provenance:** every premise propagated from a direct callee appears in the alternative's premises.
8. **Reproduces each alternative through its own route,** compared field by field.
9. **Emits the canonical receipt:**
   - each alternative's receipt digests, statuses, premises, guarantees and provenance, every row under its condition;
   - the coverage statement;
   - `premises_discharged: false`.

   `--check` compares supplied combined receipts against this recomputation.

**For S1 the two validators' receipts are byte-identical.**

## Qualification

**The harness** `tests/ownership_adoption/keel_s1_combined.py` (`platform/production-keel-s1-alternatives`) scores 31/31 in 252 s:
- A and B are freshly verified through both routes.
- Both validators accept, with byte-identical combined receipts.
- The receipt binds the exact component receipts; one function, one condition and one point; every row conditional.
- B carries S2's provenance (W1, C1); A has none.
- `premises_discharged` is false.
- `Alternatives.lean` compiles and its 21 theorems are audited, including the non-vacuity, leakage, identity and discharge witnesses.

**Component controls**, each refused by both validators for its intended reason:

| Control | Refusal |
|---|---|
| a missing alternative | needs exactly two |
| duplicate polarity | not complementary |
| a different condition identity | not the same source-bound value |
| a different program point (the source's test changed, both receipts rebound to it) | program point |
| a different configured function identity | not the same configured function |
| a stale receipt | stale |
| a modified receipt | the native and reference receipts disagree |
| an unqualified receipt | not a qualified verification |
| lost S2 provenance | transitive provenance incomplete |
| a coordinated corruption (a non-inherited premise dropped consistently from both receipts) | does not reproduce |

**Combined-receipt corruptions**, each rejected by both validators' recomputation; the genuine receipt is matched by both:
- a missing branch premise;
- a missing branch guarantee;
- cross-alternative leakage;
- an unconditional premise;
- a fabricated allocation identity;
- lost provenance;
- `premises_discharged: true`;
- an unconditional verdict.

**Gate:** the focused gate on frozen sources, through the release runner: 22/22 passed, 0 changed (13,059 s), including `platform/production-keel-s1-alternatives` 31/31, `platform/production-keel-s1` 19/19 and `platform/nullable-calls` 51/51. **Release:** one complete immutable release-tier run (`ci/release-pinned.sh`, fresh snapshot and pinned clones, inside `lean_model.py release`, 60 s replay limit, compiled reference): **123 passed, 0 failed, 0 blocked** (18,749 s); `artifacts-final`, `source-final`, `manifest-final` rc=0; pins verified before and after. Evidence: `~/.local/share/crust/evidence/s1-d-2026-12-19/` (gate, release, harness run, timeline).

## Inventory (after acceptance)

| Kind | Record |
|---|---|
| Combined conditional function contracts | 1: S1 `kl_http_request_body_complete` (`verified_under_conditional_premises`, `premises_discharged: false`) |
| Conditionally verified alternatives | 2 (S1 A, S1 B) |
| Direct modular call sites (production) | 1 (S1 B → S2, by `call_nullable`) |
| Conditionally verified indirect dispatch sites | 3 (unchanged: on_body, S4, S2) |
| Buffer-reader obligations discharged | 14 of 19 (unchanged); F1 and F7 partial; C1–C3 open |
| Complete production lifecycles | 0 |

## Metrics

| Item | Measure |
|---|---|
| Formal composition | `Alternatives.lean`, 194 lines, 21 theorems (no axioms) |
| Validators | native `combine.cpp` 336 lines (+4 lines wiring); reference `combine.py` 219 lines |
| Production adoption | no contract or source change: the two existing alternative contracts and the harness (348 lines) |
| Qualification | harness 31 checks, 252 s; gate and release as above |
| Wall-clock implementation | about 18 min (15:32 → 15:50), plus two debugging cycles: a moved-pointer defect in the native validator; a control that tripped an earlier check |
| New resource-transition semantics | **none** (kernel and `ResourceCFG.lean` unchanged) |
| New trusted premises | none |
| Reused unchanged | both routes and their receipts; M1.2 (S2 by `call_nullable`); S1-A/B/C (accessor, decided test); the compiled Lean reference; the release wrapper |
