# L0 formal feasibility gate: results (for review)

**Review status.** The proof-only scalar cut is kernel checked. Full CFG feasibility remains open. The earlier 22-theorem draft separated an abstract cut rule from arithmetic and took preservation and returns as hypotheses. The revised 42-theorem snapshot derives those obligations for scalar paths. No executable loop, new transition, contract form or trusted premise was added.

Lean 4.19.0 compiled [L0Loop.lean](../../formal/lean/L0Loop.lean) separately from C9 with the pinned Ownership and ResourceCFG sources. [Exact statements and axiom output](../../ci/evidence/l0-review-2026-12-21/statements.txt) cover every theorem. Dependencies are confined to `propext` and `Quot.sound`. The [audit](../../ci/evidence/l0-review-2026-12-21/Audit.lean) imports the compiled module. The initial gate started at 07:57 local time. This follow-up reused the draft and took under an hour of active proof work. The original evidence is retained in `~/.local/share/crust/evidence/l0-formal-gate-2026-12-21/`.

## 1. Definitions (compiled)

**Layer 1: cut soundness over any loop system.**

| Definition | Meaning |
|---|---|
| `System S` | `body`, `back` (the back edge into the head), `exit`, `ret` |
| `Within sys s u` | the steps of one iteration from a head state: body steps, possibly an exit and further steps, never the back edge |
| `Runs sys n s u` | an execution from a head state with exactly `n` back edges taken, ending inside its last iteration |
| `Accepted sys entry Inv Post` | what the cut checker establishes, semantically: `establish : Inv entry`; `preserve : ∀ s t h, Inv s → Within sys s t → sys.back t h → Inv h`; `returns : ∀ s u, Inv s → Within sys s u → sys.ret u → Post u` |

**Layer 2: the model's facts** (`GraphArithmetic.Row`, `Holds`, `value`, `pathEntails`).

| Definition | Meaning |
|---|---|
| `SoundChecker ent` | `∀ ctx r env, ent ctx r = true → Holds ctx env → value r env ≤ 0`. Monotonicity is neither required nor assumed |
| `Spec` | `carried` (every symbol the body redefines) and `inv` (the invariant's rows) |
| `establish ent sp ctx` | every invariant row accepted by the checker; `preserve` is the same check at a back edge |
| `keep carried rows` | the rows mentioning no carried symbol (frame preservation) |
| `havoc sp rows` | `keep sp.carried rows ++ sp.inv`, the head's facts after freshening |
| `AgreeOff carried env env'` | two valuations equal off the carried symbols |

**Freshening is formalized as forgetting.** At the head, the carried symbols may take **any** values satisfying the invariant, and every fact mentioning one of them is dropped. Semantically this is what fresh symbols mean. It avoids column renaming in the proofs. The executable form must match it (§4).

## 2. Theorems (exact statements in the file)

| Requirement | Theorem | Statement |
|---|---|---|
| Arbitrary finite iteration; soundness | `cut_sound` | `Accepted sys entry Inv Post → ∀ n u, Runs sys n entry u → sys.ret u → Post u` (by induction on `n`) |
| Invariant at every head | `invariant_at_heads` | from `preserve` |
| Early returns | `early_return_sound` | a return reached inside any iteration's body satisfies `Post` |
| Invariant establishment | `establish_sound` | `SoundChecker ent → establish ent sp ctx = true → Holds ctx env → Holds sp.inv env` |
| Conservative refusal | `establish_refuses` | acceptance implies the checker accepted **every** row; any row it cannot establish refuses |
| Sound abstraction of head states, freshening, preservation of unmodified facts | `havoc_sound` | with the current context valid under `env` and establishment accepted, `havoc` holds under `env` **and** under every `env'` that agrees off the carried symbols and satisfies the invariant |
| Preservation of unmodified facts | `keep_preserved` | kept rows hold under any valuation agreeing off the carried (and fresh) symbols |
| No stale facts | `keep_no_stale` | no kept row mentions a carried symbol |
| Exit guarantees | `exit_sound` | an obligation the checker accepts in `havoc ++ [negated condition]` holds at every exit |
| Model instantiation | `pathEntails_soundChecker`, `model_establish_sound` | the model's `pathEntails` is a `SoundChecker`, via `pathEntails_sound` alone |

### Checked scalar paths

`Tree` is a proof language with two-way integer tests, checked affine assignments, back edges and separately classified returns. `Path` includes the mathematical result even on overflow. Consequently a proof cannot silently discard an unsafe path. `Derives` needs certificates for both branches, both machine bounds, every fact used after assignment, every invariant row on a back edge and each applicable return row. An assignment outside the carried set has no derivation. Substitution identities must hold for **all** valuations and are proved in the kernel.

| Theorem | Guarantee |
|---|---|
| `step_substitution` | Every valuation satisfying the input rows is safe for the entire iteration. Every outcome preserves all non-carried values and satisfies either the invariant or its specific return rows. |
| `cut_covers` | Every reached head, including any finite prefix of an infinite run, satisfies the filtered frame and invariant. Every next iteration is safe. |
| `scalar_cut_sound` | Every finite execution satisfies its applicable return contract. |
| `model_scalar_cut` | Both guarantees with `pathEntails` as the sole arithmetic checker. |
| `Double.fragment_rows` | The pinned comparison, multiplication bound and both result-definition rows have the claimed meanings on the example slot layout. |

## 3. Non-vacuity and adversarial witnesses (kernel-checked)

The arithmetic checker's search loops (`Std.Range`) are irreducible for the kernel, so no positive witness depends on evaluating `pathEntails`. Witnesses are explicit derivations and `decide` over concrete systems.

| Witness | Content |
|---|---|
| `grow_accepted` | the cut acceptance for `comp_tlsq_grow_cap`'s loop (`while (ncap < need) ncap *= 2; return ncap;`), with `Post: need ≤ result` |
| `grow_zero`, `grow_one`, `grow_three` | executions with **0, 1 and 3** iterations (8 ≥ 5; 3 → 6; 1 → 2 → 4 → 8) |
| `grow_witnesses` | `cut_sound` applied to them, all hypotheses discharged |
| `guarded_early` | an execution taking an **early return** from inside the second iteration's body |
| `false_invariant_refused` | an invariant false at entry: not established, so no acceptance |
| `failed_preservation` | `ncap ≤ need` is established at entry (3 ≤ 5) and refuted by one body step (6 > 5): the preservation obligation fails |
| `stale_fact_dropped` | the entry fact `ncap ≤ 1` holds at entry and fails after one iteration (2); freshening drops it because it mentions the carried symbol |
| `unmodified_fact_kept` | a fact not mentioning the carried symbol (`need ≤ 8`) is kept |

The stronger `Double` witnesses use an unsigned 64-bit assignment, a nonnegative carried value and the retained bound `need ≤ SIZE_MAX / 2`. `certificate`, `steps`, `input_ok`, `witnessed`, `no_wrap` and `result` establish safe doubling and the exit bound, including paths of zero, one and three iterations. `early_checked` discharges a distinct body-return obligation. `false_entry` and `bad_back` prove actual refusal by the model checker via soundness. The positive derivation uses a tiny separately proved witness checker accepting membership and two concrete inequalities. It supplies non-vacuity for the general theorem. No acceptance by the production arithmetic search or verification of the Keel function is claimed.

## 4. The arithmetic checker's non-monotonicity

- **No theorem assumes executable entailment monotonicity.** Layer 2 is stated for **any** `SoundChecker`. The model's checker enters only through `pathEntails_sound`.
- **Abstraction is semantic.** Concrete valuations at the head satisfy the havoc rows (`havoc_sound`). Nothing requires the checker to re-accept an instance state.
- **Refusal is conservative.** If the checker fails to establish or preserve a row, for any reason including incompleteness, the loop is refused (`establish_refuses`).

## 5. Remaining gate before implementation

The original T2 equality on arbitrary substitutions is too strong for successor lists. `Double.branch_specialization` reduces the actual `providerCompare` to two successors on a symbolic pair and one on the literal instance 1 < 5. A proof must show coverage of the concrete successor. It cannot require identical explorations. This finding concerns branch specialization and is separate from entailment search.

The scalar proofs establish semantic substitution and coverage for the proof language. They do **not** establish that the existing CFG store, definitions, path facts, slot ranges and history instantiate that language. The original T1–T4 gate therefore remains open at the model boundary. The next reviewed proof step is a simulation from the admitted scalar fragment of `executeInstruction` and `allNextPoints` to these paths, including allocation of unused result slots and preservation of untouched frame components. The explorer, frontend, IR and pure-scalar contract remain deferred. No executable semantics has been authorized.

## 6. Revised implementation estimates (working days)

| Increment | Work | Estimate |
|---|---|---|
| L0 model link (§5) | CFG simulation, frame concretization and acceptance linkage | 3–5 |
| L0 executable semantics | the IR headers (`loop_head`, `loop_carried`, `loop_invariant`), decoder, cut explorer in Lean and the native kernel, the freshening store operation | 3–4 |
| L0 frontend | `while` lowering with member/local conditions, the loop clause, back edges; both checkers' loop correspondence (§4 of the design) | 2–3 |
| Pure-scalar contract form | normalizers, binder, native route, receipts | 1–2 |
| L0 qualification | `comp_tlsq_grow_cap`, synthetic loops, the negatives of the design, differential | 1–2 |
| **L0 total** | | **10–16** |
| L1 (after L0 is qualified) | histories and lifetimes in T2, `child: current`, prefix, M3–M5 inside loops, then `hdr_append` against its corrected property | 6–10 |
