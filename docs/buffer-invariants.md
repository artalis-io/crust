# Buffer-state invariants (M4)

Status: **implemented, qualification in progress (2026-12-11); uncommitted, for
review.** M4 implements decisions D-M4-1 to D-M4-4 of
[production/m4-assessment.md](production/m4-assessment.md) under the M4
authorization. It is general: nothing in it names Keel.

M4 adds three things:
- opt-in relational exit obligations;
- initialized-prefix evidence across a child resize, with Keel's published
  content preservation (R5);
- the checked compound addition `r->m += e`.

It adds no general relational solver, no content values and no `memcpy`. It
leaves every undeclared provider's meaning unchanged.

## 1. Relational exit obligations (D-M4-1: opt-in)

**Entry premises and exit obligations are separate declarations.**
- An entry relation (`relations` → `entry_relation`) remains a trusted
  premise, and is never an exit guarantee.
- An exit relation (`exit_relations` → `exit_relation`, same forms) is a
  **mechanically established exit guarantee**.

**The check.** At every return of a borrowed provider, each declared exit
relation is evaluated over the members' **current** values. That means the
symbol (or integer) each member's cell holds at that return, not its entry
symbol. The check uses the existing affine entailment (`pathEntails` over
`pathContext`):

- `a ≤ b`: the facts entail `cur(a) − cur(b) ≤ 0`.
- `x > 0 ⇒ a ≤ b`: either of these suffices:
  - the facts entail `cur(x) ≤ 0`;
  - the context rebuilt from the path facts **with `cur(x) ≥ 1` added as a
    fact** entails `cur(a) ≤ cur(b)`. Rebuilding matters: conditional entry
    relations, such as `max > 0 ⇒ len ≤ max`, are then activated under the
    assumption.

    The first implementation added the assumption to an already-built
    context. That missed the activation, so a provider with an early return
    was refused under the conditional relation. The source-level work found
    this; both engines had agreed, so differential testing could not.
    Corrected in both engines, with a graph control.

**Immutable symbols.**
- A member store rebinds the member to the stored value's symbol.
- Path facts remain facts about the symbols they were stated over.
- A relation is restored only when the facts entail it over the new symbols.
  A fact about a rewritten member's old symbol is never transferred to it.
- The facts are path-specific, so every return path is checked separately.
- A member without a current value (an uninitialized cell) fails the check.

**Lean** (`exitObligations`, `exitRelationHolds`, `memberRow`):

| Theorem | Statement |
|---|---|
| `exitRelation_le_sound` | If an `a ≤ b` exit relation is accepted, then the current rows of `a` and `b` exist and, for every valuation satisfying the return's premises (`ExitPremises`: the path facts, ranges and entry relations, and each conditional entry relation as an implication), `value(a) ≤ value(b)` |
| `exitRelation_conditional_sound` | The same for `x > 0 ⇒ a ≤ b`, for every such valuation with `value(x) ≥ 1` |
| `prefix_sound` | An accepted prefix obligation: the length member's current value is at most every bound of the current child, or at most 0 for a null child, under the same premises |
| `exitObligations_declared` | An accepted return of a declaring program has path facts under which every declared relation and the prefix obligation are accepted |
| `exitObligations_undeclared`, `borrowedExit_undeclared` | A program that declares nothing is checked exactly by the M3 invariant |
| `value_rowSub`, `value_rowConst`, `*_length`, `dot_rowSub`, `dot_replicate_zero` | The arithmetic of rows |

**The checked predicate** at every return is
`borrowedExit p f = borrowHolds p f && exitObligations p f`.

`borrowHolds` (the M3 receiver invariant) is unchanged, so its theorems, and
their axioms, are unchanged. M4 first placed the obligations inside
`borrowHolds`. Because its definitions then referred to `pathEntails`
(`[propext, Quot.sound]`), the historical theorem
`borrowHolds_shared_unchanged` gained `Quot.sound`. The separate predicate
restores its axioms exactly.

**Native** (`borrowedReturn`): the same check, with `CR008` "declared exit
relation not established over the members' current values".

## 2. Initialized prefix (D-M4-2, D-M4-3)

**Declaration.** `initialized: "len"` (`entry_initialized M`) is two things:
- an **entry premise**: the first `cur(M)` bytes of the owned child are
  initialized;
- an **exit obligation**: at every return, the first `cur(M)` bytes of the
  current child are initialized.

**Representation.** Each allocation lifetime carries `prefixBounds`, keyed by
its lifetime name (`AllocationName`), so it never transfers to another
lifetime. It is a list of symbols `S`.

- **A nonempty `S`** means that at least the first `min(S)` bytes of **that
  lifetime** are initialized.
- **No list, or an empty one,** is **no evidence**, and the exit check
  refuses it. An empty list never means "unbounded".

`childBounds_current` states the exit check's bounds exactly: the current
child's lifetime's nonempty `S`, and, for a replacement, its captured extent.
No `min` term is introduced. The exit check needs `cur(M) ≤ s` for every
`s ∈ S`, plus the replacement's captured extent. With a null child it needs
`cur(M) ≤ 0`.

| Event | Evidence |
|---|---|
| Entry | The child: `S = [entry symbol of M]` |
| Reallocation **failure** | Unchanged: the history is unchanged (`resizeChild_failure_history`) |
| Reallocation **success, R5** | The replacement inherits the child's `S` (`resizeChild_success_prefix`). The discharge adds its captured extent `NEW` (`dischargePrefix_pending`), so the bound is `min(S ∪ {NEW})` (the first `min(old prefix, new extent)` bytes). |
| Reallocation **success, no R5** | No evidence (the conservative M3 behaviour) |
| Any other effect | Unchanged (keyed by lifetime, so it survives the install move) |

**R5.** `"preserves": "prefix"` on an `allocator_resize` contract emits
`resize_preserves_prefix`. It is an assumed premise, bound to Keel `ee63966`
`allocator.h:22–24`: "The first min(old_size, new_size) bytes hold what the
original held there".

**What the prefix model does and does not claim:**
- **Provable growth:** when `S` already bounds the length, `min(S ∪ {NEW})`
  needs no new fact.
- **Shrinkage:** the bound falls to `NEW`. A length above `NEW` is refused.
- **Newly added bytes:** never initialized by a resize. Claiming them, for
  example `len := NEW` after growth, is refused.
- **Four distinct quantities, never identified:**
  - the requested allocation extent (the captured symbol);
  - the established initialized extent (`S`);
  - the logical length (the `M` member);
  - byte contents (not modelled).

## 3. Checked compound assignment (D-M4-4)

`r->m += e` (a size_t entry-scalar member, a size_t value operand) lowers
exactly as `r->m = r->m + e`:
- the member load;
- a checked `value_add` (`CR008` unless `cur(m) + e ≤ SIZE_MAX` is entailed);
- `store_value`.

Because the lowering is the existing one, the existing semantics and
theorems apply. Constraints:
- **Single evaluation:** the base must be the receiver variable itself.
- **Promotions:** operands whose computation type is not size_t's canonical
  type are refused.
- **Authority:** exclusive receivers only, unchanged.

## 4. Changed statements and legacy preservation

**Against M3 HEAD:** 398 theorems; 2 statements changed; 0 removed; 20 added.

- `borrowedProviderInvocation_sound` and
  `borrowedScalarProviderInvocation_sound` state the checked predicate,
  `borrowedExit`, in place of `borrowHolds`. `borrowedExit_undeclared` makes
  them their previous statements for every program that declares no exit
  obligation, which is every previously admitted program.

**Axioms.** Every public theorem from before M3 and from M3 keeps exactly its
previous axioms (all 310 compared one by one). The 20 new theorems are
constructive:
- 11 depend on `[propext, Quot.sound]`;
- 8 on `[propext]`;
- 1 on no axioms.

There is no `sorry`.

**Generated certificates and receipts** of contracts without the new fields
are unchanged.

## 5. Interaction with the pending replacement

- A provider never returns with a replacement pending, so the exit
  obligations are evaluated after the discharge.
- The discharge is what adds `NEW` to the replacement's bounds.
- The window still admits only moves, the extent store and scalar
  computation. `+=` is a load plus a store, so it is refused inside the
  window, exactly as an explicit load is.

## 6. Source level

**Contract.**
- The entry clause gains:
  - `exit_relations` (the same forms as `relations`, over declared scalars);
  - `initialized` (a declared scalar; it needs an owned child).
- `allocator_resize` gains `"preserves": "prefix"` (R5).

Lowering emits the headers and always creates the facts slot when an exit
obligation is declared. It emits `resize_preserves_prefix` exactly when the
program resizes through a preserving interface.

**Correspondence.** Both checkers bind the new headers to the contract
exactly and refuse an extra, missing or altered header. They match `+=` as
load, add, store. Their traces are identical.

**Receipts.**
- The initialized clause is a trusted entry premise (E10).
- Declared exit relations and the prefix bound are mechanically established
  guarantees (`ensures`).
- R5 is an assumed published allocator obligation.

Receipts of undeclared contracts are byte-identical: the Keel receipts at
`ee63966` compare equal.

**M3 receipt-text correction.** The resize interface's premise row was
rendered with the release text. It now states R1–R4, and R5 when declared, as
assumed published obligations. This changes the `requires` text of M3 fragment
receipts. Those receipts are generated during qualification and are not
committed, so no committed receipt changes.

**Native route.** A dangling pointer in the ensures rendering (a temporary
row) is fixed.

**Source suite** (`contracts/buffer-invariants`): 16 cases with identical
verdicts from both routes, and 5 corruptions refused with identical traces.
- The transcription of `buf_on_data` lines 15–30 and 40 at `ee63966` verifies
  **without the copy**, declaring `len ≤ cap` and
  `max_size > 0 ⇒ len ≤ max_size`. It is synthetic evidence.
- The same transcription with `initialized: "len"` is refused on the prefix:
  `len += n` claims bytes only the copy initializes (M5).

**Formerly a conservative refusal.** On the R5 growth path, `len ≤ new_cap`
holds. The M2c/M2d procedure missed it: after equality substitution, one
elimination step needed 25 × 58 = 1,450 pairs, over the 1,024-pair limit. The
authorized fallback (§8) establishes it with plain elimination (840 pairs),
and the case is now verified.

## 7. Production (`buf_on_data`, `ee63966`)

Independent of `memcpy`, and established synthetically on the transcription
(lines 15–30 and 40, without the copy):
- `len ≤ cap` and `max_size > 0 ⇒ len ≤ max_size` over the members' final
  values, on every path;
- the checked `len += len` update;
- the reallocation's failure preserving all evidence;
- under R5, success preserving the old initialized prefix (graph level).

**Requires M5:**
- the copy's bounds and its byte-source use (line 39);
- the extension of the initialized prefix to the new length, and hence the
  initialized-prefix exit guarantee for the append.

The complete function remains unverified and is refused at line 39.
Production evidence counts are unchanged.

## 8. The entailment's plain-elimination fallback (an independently reviewable completeness improvement)

`pathEntails` keeps its primary attempt unchanged: the constant goal, or
elimination after equality substitution (M2d). **Only when that establishes
nothing** does it eliminate over the **original** premises with the negated
goal.

Both attempts keep `GraphArithmetic.close`'s limits:
- 96 premises;
- 1,024 pairs per elimination step;
- coefficient magnitude below 2^512 in Lean; checked `__int128` natively.

The total budget is therefore at most two bounded eliminations, at most
2 × (row width − 1) × 1,024 pair combinations. A conclusion comes only from a
complete, checked infeasibility certificate, so a limit-exhausted or partial
attempt never establishes anything. Exact integer quotient semantics are
untouched: the fallback sees the same rows.

**Soundness** (`pathEntails_sound`, statement unchanged, axioms unchanged at
`[propext, Quot.sound]`): each certificate refutes the negated goal, directly
in the fallback, through `substitute_holds` in the primary attempt.

**Controls** (`contracts/entailment-fallback`; the probes are
`crust-ir --entails-rows` and Lean `entails-rows`, which report which attempt
succeeds):

| Case | Expected verdict |
|---|---|
| The production-derived growth case (1,450 vs 840 pairs) | `fallback` |
| The same with an unrelated premise | `fallback` |
| A 33-way equality fan-out (1,122 plain pairs) | `primary` only |
| Direct and constant goals | `primary` |
| Two non-entailments | `undecided` in both attempts |
| A true entailment over 97 premises | `undecided` (limit) |
| A true entailment whose every attempt exceeds the pair limit | `undecided` (limit) |

A seeded small-domain comparison bounds every variable to [0, 3]: every goal
either engine establishes holds for every satisfying valuation (brute force),
and the engines agree.

**Performance.** About 4–8 ms per probe natively, the elimination dominating.
The fallback costs nothing when the primary attempt succeeds.

## 9. The frozen-reference control (an authorized infrastructure correction)

`contracts/native-correspondence-frozen-reference` compares the current
Python checker with its frozen pre-trace revision `ea1a812`. The comparison
is now split in two.

**Historical compatibility:**
- Seeded mutations draw from the decoder keywords **frozen at the reference
  revision** (`reference/keywords.txt`, checksummed).
- A graph using a directive introduced since (M1–M4) is excluded from the
  comparison and reported.

**Current vocabulary:**
- Seeded mutations over the complete current vocabulary require the traced
  and untraced checker to agree.
- Every graph the native reader rejects as malformed is counted as rejected
  or reported. Where the checker alone accepts such a graph, the reader still
  refuses it, because the reader runs first in every route.
- `resize_child 4`, the mutation that exposed the original failure, is a
  permanent control: both the reader and the checker must reject it.

## 10. Malformed graphs and the pipeline (M4 closure)

The control's current-vocabulary pass found **23 graphs that the native
reader rejects as malformed, but the standalone Python correspondence checker
accepts**. The checker binds a graph to its source; it is not a total parser
of the graph format.

All 23 are stored as permanent controls in
`tests/contracts/native_correspondence/fixtures/malformed_pipeline.json` and
`contracts/malformed-graph-pipeline`.

**Native reader validation is an explicit prerequisite of every route that
issues verification evidence:**

- `crust verify` re-reads the lowered graph through the native reader before
  the linked kernel. `native_verified` requires every phase.
- The Python/Lean route runs the native kernel (`crust-ir`) on the lowered
  graph and requires `native-invocation-checked` before any verified status.
  It then replays the graph in Lean.
- `crust correspond --graph`, the only route that accepts an external graph,
  is a qualification instrument and issues no verification status.

No route bypasses the reader, so none of the 23 can produce evidence.

**One decoder difference.**
- The native reader rejects any blank line; the Lean decoder skips blank
  lines.
- Two of the 23 differ from their originals only by an added blank line. The
  Lean decoder judges each exactly as the normalized graph: one accepted (the
  original verified program) and one rejected.
- Every other malformation is rejected by both decoders.

Standalone checker hardening is deferred as a separately tracked
defense-in-depth item; the frozen checker is not modified.
