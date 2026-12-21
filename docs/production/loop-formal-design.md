# Loop verification: bounded formal design for L0 and L1 (proposal for review)

Status: **design only.** No loop semantics, IR form, checker rule or contract form is implemented. It builds on `loop-assessment.md` (the local borrowed-provider direction, approved in principle) and the DC1 gate's method (`DirectRecord.lean`): state the theorems over the existing definitions, gate feasibility for a bounded time, then implement.

The guarantee is **partial correctness for any number of iterations**: every normal return of every execution satisfies the contract. Termination is not claimed. Bounded unrolling is not the mechanism.

## 1. Common structure (L0 and L1)

### 1.1 Contract and IR

- **Contract.** A loop clause names the loop by its source statement (file, line, the `while`'s condition expression) and gives:
  - `carried`: the members or locals the body may modify, all of them;
  - `invariant`: relations over current values, entry symbols and formals, in the existing E9 relation vocabulary (`le`, `le_if_positive`), plus, for L1, the child and prefix clauses of §3.

  An invariant is a trusted statement **only of the user's choosing**: it is checked (established on entry, preserved by the body), never assumed.
- **IR.** Three header forms per loop: `loop_head B id`, `loop_carried id SLOT…` and `loop_fresh id SYMBOL…` (fresh symbol slots, as dispatch already declares). Plus `loop_invariant id ROW…`, the affine rows of the existing facts form. A back edge is admitted only to a declared loop head, and the head block's terminator is the loop condition (`compare_branch`).

### 1.2 Exploration: the cut rule

`checkOutcomesCut` is a new definition beside `checkOutcomes`, which is unchanged. An exploration point carries the set of loop heads it is inside.

1. **Entry edge** into head `B` (from outside the loop):
   - **Establishment:** the current frame must entail the invariant. Every invariant row is entailed by the path context (`pathEntails`, the existing procedure); for L1 the child and prefix clauses must hold (§3).
   - The point then **continues from `havoc(inv, f)`**, not from `f`.
2. **Back edge** into `B` (from inside its body): **preservation**. The current frame must entail the invariant, by the same checks; then the path **ends, accepted**. The cut is what makes the explored tree finite.
3. **The loop exit** is the head's negated condition, a successor of the havoc'd head. It continues forward with the condition's negation in the path facts.
4. **Early returns** from the body are ordinary returns from havoc'd states. They are judged by the unchanged return check (`borrowedExit`, the void or scalar outcome).

### 1.3 `havoc(inv, f)`: loop-modified state and frame preservation

- **Loop-modified state.** Each carried slot gets its fresh symbol:
  - for a scalar local: `.value k'`;
  - for a member cell (L1): `.symbol k'` in the root's object.

  Each fresh symbol ranges over its type.
- **Frame preservation.** Path-fact rows are **kept exactly when their support avoids every carried symbol**. Rows that mention a carried symbol are dropped, and the invariant rows are added. Uncarried slots, cells, loans, the root and the descriptor are unchanged.
- **Fresh symbolic values.** Fresh slots are distinct from every literal, token, entry symbol and earlier fresh symbol. This is the existing `freshOk` discipline of dispatch, reused.
- **The carried set must be complete.** The establishment check also verifies, syntactically on the body's graph, that every slot written inside the loop is declared carried. The correspondence checkers verify the same set from the source (§4).

### 1.4 The theorems to establish (the formal gate)

Stated over the unchanged definitions, plus the new `checkOutcomesCut` and `havoc`:

| # | Theorem | Content |
|---|---|---|
| T1 | `havoc_instance` | every frame `f` that entails `inv` at the head is an instance of `havoc(inv, f₀)`: there is a substitution σ of the fresh symbols with σ(havoc) agreeing with `f` on every slot, cell and history entry, and with every havoc row true under σ wherever `f`'s rows hold |
| T2 | `step_substitution` | the provider transitions commute with symbol substitution, `executeInstruction p (σ f) op = (executeInstruction p f op).map σ`, for the operations the loop body may contain. This is the same proof pattern as `DirectRecord.lean`'s rebase commutation, with symbols in place of the root's allocator |
| T3 | `cut_covers` | by induction on the iteration count n: every path of the unrolled program with n iterations reaches the head in a frame that entails `inv`. The base is the establishment check; the step is T1, T2 and the preservation check |
| T4 | `checkOutcomesCut_sound` | if `checkOutcomesCut` accepts, then `OutcomePath` holds for every unrolled path, so every normal return of every execution satisfies `resume` |

**The proof's hard point.** The arithmetic checker is a certificate search. Adding rows can change its elimination choices, so the *procedure* need not be monotone even though its *soundness* is. T3 is therefore stated **semantically**: every concrete valuation reaching the head satisfies the invariant rows (`pathContext_sound` / `pathEntails_sound`). It does not claim that the checker would re-accept the instance. The instance run follows the havoc run's decisions under σ, by T2. Branch outcomes undecided in the havoc run were all explored, so the instance's actual branch is among them.

**Gate.** One to two working days for T1–T4 over L0's operation set, with the same stop rule as DC1: if T2 or T3 fails, stop and report. Expected axioms: `propext` and `Quot.sound`.

## 2. L0: scalar loop invariants and a minimal pure-scalar contract form

- **Pure-scalar contract form** (C6, minimal part). It covers a function of `size_t`, unsigned and signed integer formals returning an integer, with no pointer formals, no record and no calls.
  - Contract shape: `{"effect": "scalar_function", "parameter": {"formals": [TYPES], "result": TYPE, "requires": [ROWS over formals], "ensures": [ROWS over formals and result]}}`.
  - `requires` holds trusted caller premises in the existing provider-input class (M5), declared per formal.
  - `ensures` holds obligations checked at every return.
  - It needs a native-route admission path and the Lean provider replay with formals bound as entry symbols (as `inputValues` already does), and no new transition.
- **Loop facts.** Carried scalar locals only. No resource state changes in the loop.
- **First production target: `comp_tlsq_grow_cap`** (Keel `completion_http_server.c:297`):

  ```c
  size_t ncap = cur ? cur : KL_TLS_FLUSH_CHUNK;
  while (ncap < need) ncap *= 2;
  return ncap;
  ```

  - Property: `requires need <= SIZE_MAX / 2`, as both callers establish (`add` and `len` are at most `SIZE_MAX / 4`); `ensures result >= need`; every `*= 2` is free of wrap.
  - Invariant: `true`. Inside the body, the negated exit condition `ncap < need` and the premise give `ncap * 2 < SIZE_MAX`. At exit, `ncap >= need`.
  - Carried: `ncap`. Termination (with `cur = 0` and `KL_TLS_FLUSH_CHUNK = 0`) is out of scope.
  - What it exercises: the cut, the fresh symbol, frame rows (the premise row on `need` survives), and the exit fact. L0 needs nothing else: no record, no DC1, no layout capability.

## 3. L1: resource-carrying loop invariants

Everything in L0, plus the following.

- **Current resource identity.** The invariant's `child: current` clause means: the child is live from the descriptor's instance (E4/E4d), installed in the root's lifetime at its member, related to its extent member, with no replacement pending. This is the condition `borrowChildCurrent` already decides. At the havoc'd head the child is a **fresh lifetime**, `.created` from a reserved counter value, installed and related to the root's identity. Its evidence is the instance of the entry child, and the root's identity is kept.
- **Lifetime retirement and replacement.** Inside the body: the unchanged M3 rules (resize, pending, install, re-relate). At the back edge, `child: current` must hold again, which needs any resize's pending replacement discharged first. The retired lifetimes cannot be reached from the havoc'd state.
- **Initialized prefix.** The clause `prefix: ≥ M` names a member `M`. At the head, the fresh child's `prefixBounds` is `[M's fresh or kept symbol]`. Preservation requires the current child's bounds to entail `≥ M`, which R5 and the M4 discharge establish across a resize.
- **Carried member cells.** These get fresh symbols in the root's object, and the extent member's symbol is the child's captured extent: the E6 relation is re-established by the clause, not assumed.
- **Early returns.** A failed `kl_realloc` in a later iteration returns from a havoc'd state. The return check judges it against the **current** child, which is exactly the corrected `hdr_append` failure clause. The original clause would correctly fail here.
- **Extra theorem for the gate.** T2 also covers the M3, M4 and M5 operations, and T1 also covers the history: lifetimes, installation, relation and prefix bounds. This is the larger half of the gate.

**Resource-loop production target: `hdr_append`, under its corrected property** (`corrections.json`). Invariant:
- `hdr_len = hdr_len₀` (not carried);
- `hdr_len <= hdr_cap`, `hdr_cap₀ <= hdr_cap`, `hdr_cap > 0`;
- `child: current`;
- `prefix: ≥ hdr_len`.

Carried: `hdr_cap` and the child.

**`hdr_append` also needs a third capability, besides DC1 and L1.** The DC1/DC2 benchmark rerun found that the `KlHttpResponse` layout has members the integer-record layout model refuses (`unsupported integer record member`):
- the enum `body_mode`;
- the function-pointer members (the stream callbacks).

It therefore needs **C9: unmodeled enum and function-pointer members**. They would carry no cell and admit no access, exactly as P5 already treats nested record and array members. This is a small admission change, and it must come with a correspondence obligation that no access to such a member occurs. It is not part of L0 or L1, but it precedes the production target.

## 4. Independent source correspondence

Both checkers, independently:

1. **The loop statement:**
   - the `while` at the contract's source position;
   - its condition matched to the head's `compare_branch`, by the existing `branchOn` path-fact correspondence;
   - the body's blocks being exactly the statement's.
2. **Back edges:** exactly the statement's continue points (the end of the body, `continue`) target the head. No other back edge exists. `break` corresponds to an edge to the exit block.
3. **Carried set:** every variable or member assigned within the body (`=`, compound assignment, increment, the M3 install) is in `carried`. Nothing outside the carried set is assigned in the body.
4. **Invariant binding:** each invariant row names declared symbols: entry symbols, formals' symbols, and carried slots' fresh symbols in declaration order.
5. **Early returns:** each `return` in the body corresponds to a return block reachable from the havoc'd head.

## 5. Controls (for the eventual implementation)

| Kind | Controls |
|---|---|
| Positives | L0: `comp_tlsq_grow_cap`, and a synthetic counting loop. L1: synthetic `hdr_append` on an embedded record (`buf_on_data` with a `while`), then the same on a direct record |
| Negatives | invariant not established on entry; not preserved; a carried slot omitted; an uncarried slot written; a back edge to a non-head; invariant rows naming a fresh symbol of another loop; `child: current` with a pending replacement at the back edge; prefix not preserved without R5; the **original** `hdr_append` failure clause (must be refused); a loop whose exit fact is needed but whose condition is not the head's terminator |
| Formal | T1–T4 kernel-checked, axioms `propext` and `Quot.sound`; non-vacuity witnesses with at least two iterations taken; a witness refuted by each of the preservation checks |
| Differential | native and Lean cut explorations agree on every qualification graph and mutation |

## 6. Order and stop rules

1. **L0 formal gate** (T1–T4, scalar operations), then **L0 implementation**: the pure-scalar form, the cut rule, the checkers, `comp_tlsq_grow_cap`.
2. **L1 formal gate** (T1–T2 extended to histories and M3–M5), then **L1 implementation**, with the synthetic embedded and direct `hdr_append`.
3. **C9** (unmodeled enum and function-pointer members), then the production `hdr_append` against its corrected property: the first candidate for meaningful resource verification on `keel-http-response-52`.

Each step is reviewed before the next, and each is measured on the unchanged 52-function benchmark.
