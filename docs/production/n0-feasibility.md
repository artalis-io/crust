# N0: formal feasibility gate for nullable direct application (M1.2)

**Status: N0 is complete and returned for review.** Nothing is integrated into the repository's model.

## Setup

- **Scratch only.** The repository's `formal/lean/ResourceCFG.lean` is unchanged (sha256 `1c783e85…`, verified after N0). N0 imports a byte-identical copy.
- **Toolchain:** the pinned Lean 4.19.0. The model copy compiles in 293 s; N0 and its witnesses compile in under 5 s.
- **Evidence** is in `~/.local/share/crust/evidence/s1-2026-12-18/n0/`:
  - `N0.lean` (sha256 `3d7cf629…`);
  - `N0Witness.lean` (sha256 `003c2b0e…`);
  - `Ax.lean` and `axioms.txt`;
  - `manifest.sha256`.
- **Stand-ins.** In N0, the proposed `Program.nullableTargets` field is a parameter `targets`. The proposed `Term.callNullable` arms are separate functions:
  - `nullableCallStep`, for `frameTargets`;
  - `nullableSuccessors`, for `successors`;
  - `nullableCallHistory`, for `afterEffect`.

  Their bodies are the bodies the arms will have.

## Axioms

| Theorems | Axioms |
|---|---|
| 54 audited: every theorem in `N0.lean` and `N0Witness.lean` | — |
| 48 | `[propext, Quot.sound]` |
| 1 | `[propext]` |
| 5 | none |

- There is no `sorry`, `native_decide`, `admit` or new axiom, and no unproved internal assumption.
- Every set is a subset of the model's historical set (`propext`, `Classical.choice`, `Quot.sound`).

## Compiled definitions (exact text in `N0.lean`)

- **`NullableSummary`** is `{ live : DispatchSummary, nullValues : List (Option Int) }`.
- **`nullableSummaryOf P`** is defined when all of these hold:
  - `P.entryRootNullable`;
  - `P.receiver.isSome`;
  - every null start passes `nullRootInvocation`.

  It is then `⟨summaryOf P, dedupKeys (values of returnOutcomes over nullRootStarts P)⟩`, and is refused if that value list is empty.
- **`receiverNullAt`** holds when the caller's root slot is `.null`, no root lifetime is live, and `recv = root`.
- **`nullApplicationAdmitted`** is `receiverNullAt` plus `permissionOk`, the result-test rule, the arity checks and `argumentOk` for every argument. These are the existing checks; there is no claim on a record.
- **`nullableCallAdmitted`** is `directResolves` together with either `nullApplicationAdmitted` or the **unchanged** `applicationAdmitted` with `N.live`.
- **`nullCallStores`** gives one successor per null value, with the store unchanged.
- **`dispatchStoresWith` and `dispatchHistoryWith?`** are the existing bodies of `dispatchStores` and `dispatchHistory?` with the summary given as a parameter.
- **`nullableSuccessors`, `nullableCallStep` and `nullableCallHistory`** are the proposed term arms: the null case changes nothing; the live case is the common application.

## Compiled theorems

**Refactor (definitional; the existing definitions are the `With` forms after their lookup).**
```lean
theorem dispatchStores_with : dispatchStores p s pr cur fr test yes no =
  (p.dispatchTargets.lookup pr).bind (fun S0 => dispatchStoresWith p s S0 cur fr test yes no)
theorem dispatchHistory?_with : h.dispatchHistory? p o pr cur fr =
  (p.dispatchTargets.lookup pr).bind (fun S0 => dispatchHistoryWith? h p o S0 cur fr)
```

**The summary.**
```lean
theorem nullableSummaryOf_spec (h : nullableSummaryOf P = some N) :
    P.entryRootNullable = true ∧ P.receiver.isSome = true ∧ summaryOf P = some N.live ∧
    (nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1)) = true ∧ N.nullValues ≠ [] ∧
    ∃ outs, (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) = some outs ∧
      N.nullValues = dedupKeys (outs.flatten.map (·.2))
```

**Null-return outcome coverage.** This is proved separately from the frame.
```lean
theorem nullable_null_coverage (sum : nullableSummaryOf P = some N) (start : q ∈ nullRootStarts P)
    (ret : Returns (providerKind P) P q f r) : outcomeInt _ r ∈ N.nullValues
```

**The provider's null alternative premises nothing and retains nothing.**
```lean
theorem nullable_null_return_vacant (sum : nullableSummaryOf P = some N) (start : q ∈ nullRootStarts P)
    (ret : Returns (providerKind P) P q f r) :
    f.store.all vacant = true ∧ (∀ i, q.history.live i = none) ∧ q.history.pending = none
```

**Receiver exclusivity, and dispatch's live-receiver requirement.**
```lean
theorem receiverNullAt_spec (h : receiverNullAt p f recv = true) :
    ∃ e, p.entryRecord = some e ∧ e.root = recv ∧ f.store[recv]? = some .null ∧ f.history.live e.root = none
theorem nullApplication_receiverNull : nullApplicationAdmitted p f N recv args fr test = true →
    receiverNullAt p f recv = true
theorem applicationAdmitted_live : applicationAdmitted p f S recv args cur fr test = true →
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root
theorem null_excludes_live : nullApplicationAdmitted p f N recv args fr test = true →
    applicationAdmitted p f S recv args cur fr test = false
theorem dispatchAdmitted_live : dispatchAdmitted p f slot recv pr args cur fr test = true →
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root
theorem null_receiver_no_dispatch : receiverNullAt p f recv = true →
    dispatchAdmitted p f slot recv pr args cur fr test = false
theorem applicationAdmitted_ready : applicationAdmitted p f S recv args cur fr test = true → receiverReady p f = true
theorem receiverReady_bytes : receiverReady p f = true → p.entryRecord = some e →
    ∃ a k n, f.store[e.root]? = some (.bytes (some a) k n)
```

**Null-receiver application: frame, history and soundness.**
```lean
theorem nullable_null_frame (step : nullableCallStep p targets F recv pr args cur fr test yes no = some out)
    (target : targets.lookup pr = some N) (isNull : receiverNullAt p F recv = true) :
    out = nullCallStores F.store N test yes no ∧ ∀ x ∈ out, x.store = F.store
theorem nullable_null_history (target : targets.lookup pr = some N) (isNull : receiverNullAt p F recv = true) :
    nullableCallHistory F.history p targets o pr cur fr = F.history
theorem nullable_null_sound (step : nullableCallStep p targets F recv pr args cur fr test yes no = some out)
    (target : targets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isNull : receiverNullAt p F recv = true)
    (start : q ∈ nullRootStarts P) (ret : Returns (providerKind P) P q f r) :
    (⟨dispatchTarget test (outcomeInt _ r) yes no, F.store⟩ : Fact) ∈ out ∧ (∀ x ∈ out, x.store = F.store) ∧
    nullableCallHistory F.history p targets o pr cur fr = F.history ∧
    f.store.all vacant = true ∧ (∀ i, q.history.live i = none) ∧ q.history.pending = none
```

**Live-receiver application.** This has exactly `call_summary_sound`'s conclusion, for `N.live`. It is proved by the existing `dispatch_summary_core`, through the unchanged `applicationAdmitted`, `applicationAdmitted_bridge`, `freshOk_spec` and `claims_sameCur`. That is the same proof route as `application_summary_sound`, so there is one application proof.
```lean
theorem nullable_live_sound (step : nullableCallStep p targets F recv pr argList cur fr test yes no = some out)
    (target : targets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isLive : receiverNullAt p F recv = false) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r) (hfs …) (hrows …) (hc …) (hf …) (hp …) (inst …) :
    ∃ cl ∈ N.live.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store N.live cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P N.live f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P N.live f envp) i = envc i
```

## Kernel-checked witnesses (`N0Witness.lean`, by `decide` and term proofs)

**The pair.**
- **Provider `wPn`.** M1's nested callee, made nullable with S2's shape:
  - `present 1 2 1`;
  - on null, return 1;
  - on live, dispatch completion, then return 0.
- **Caller `wCn`.** M1's nested caller with a nullable root.

**The summary.**
- `nullableSummaryOf wPn` exists.
- Its `nullValues` are `[some 1]`.
- Its live summary **equals** M1's `summaryOf wPg`: the null test changes no live class.

**The null case.**
- From the caller's null start: `receiverNullAt` holds, and the step is `some [⟨1, store unchanged⟩]`.
- `nullable_null_sound` is instantiated with every hypothesis discharged. The provider's actual null-start return is built through `Returns.next` and `Returns.here`.

**The live case.**
- From the caller's live start, the receiver is not null and there is one successor.
- `nullable_live_sound` is instantiated with every hypothesis discharged. The provider's live return goes `present → dispatch → return 0` (`Returns.next` twice, then `.here`), with its ExitPremises checked.

**Adversarial witnesses.**
- Without direct resolution: no transition.
- A plain `.call` from the null state: no transition (`frameTargets … = none`).
- A receiver other than the root (slot 3): no transition, in both the null and the live state.
- Routing: with `test = (== 1)`, the null return goes to `yes`.
- **Coverage tested separately from the frame.** A tampered summary claims null value 0. It keeps the store unchanged, yet routes only to `no`, so the provider's actual return (value 1, routed to `yes`) is not among the successors.

## Critical null-receiver soundness (directive §2)

The proof does not rest on collecting null values alone. `nullable_null_sound` combines three things:
1. **Coverage.** Every null return's value is summarized.
2. **The callee side.** The provider's null start premises nothing: no live allocation, no pending operation. Every null-receiver normal return retains nothing: `vacant`, meaning no owner, bytes, sized or loan binding. This is the criterion the model already uses for a provider that retains nothing (`safeProviderInvocation`, the consumed-record summaries).
3. **The caller side.** The successors carry the caller's store unchanged, which includes its resource bindings and its path-facts binding. The history is unchanged. No fresh symbol is bound.

Why nothing needs representing in the caller, item by item:

| Concern | Why unchanged caller state is justified |
|---|---|
| Resource and lifetime identities | The callee's null start binds nothing of the caller's. The root is null, and the store is empty apart from ranged scalars and empty facts (`nullRootStarts`). No live or pending identity exists (proved). The callee can therefore consume, release, transfer or alias no caller identity. Whatever it creates is gone by its return (vacancy, proved). |
| Nested direct calls | In the callee's null start a `.call` has no transition, because `applicationAdmitted` needs a live root (witnessed: `w_null_call_refused`). A nested `.callNullable` takes its own null case, which is unchanged state. Any nested effect is part of the callee's own checked execution, which ends vacant. |
| Omitted E2 member writes | These are represented in neither alternative's abstract state. Member writes are at path levels below the receiver, and the caller's abstract state tracks only its receiver record (absent here) and its child. The writes stay covered by the propagated W premises, exactly as in the live case. **The boundary is unchanged.** |
| Imported contracts | These are trusted read-only C rows, the same in both alternatives and propagated as in M1. |
| Conditional premise applicability | `nullable_null_sound` has no hypothesis about the callee's record (E1–E12). Those premises are not used in the null case. P rows above the receiver, W, C, I1, N1 and T1 remain as in M1. |
| Frame | `∀ x ∈ out, x.store = F.store` and the history equality (proved). |
| Scalar facts | The facts binding is part of the unchanged store. The callee's facts are its own. The result value only routes control. |

**Missing condition: none** within the existing admitted model.

**The one boundary, stated explicitly.** Like M1's live theorem, the null theorem relates the callee's own checked executions to the caller's abstract transition. The model gives each program its own abstract store and history, and a callee reaches caller state only through its receiver and arguments. With a null receiver and value arguments, that leaves nothing. This is the same basis as `application_summary_sound`'s frame (`classStore` changes only the receiver's fresh symbols and child), not a new premise.

`nullApplicationAdmitted` keeps `argumentOk`, which is stricter than the null start needs because the null start premises no regions. This is conservative.

## What N0 does not do (left for implementation, by design)

- **The `Program` field and `Term` constructor**, with the 36 `Term` matches. Catch-all arms on verification-critical matches get explicit constructor handling. The 6023 receiver-root predicate gets an explicit `.callNullable` arm and a permanent control.
- **`decodeCallerAt`, `decodeCallerAt_nullableTarget`, `nullableTargets_not_dispatch`**, and the authorized `decodeCallerAt_base` change, with `decodeCallerAt_base_nonNullable`.
- **The decoded and closed forms** (`callNullable_closed_sound`), and proof repair in the invariant lemmas.
- **The kernel port, the frontend and both checkers.**
- **The `nullable-summary` subcommand.** It calls `nullableSummaryOf` itself, with no separate diagnostic implementation.
- **The qualification controls.** These include the false-fact-preservation control, null receiver versus null child, nested limits, and refusal of nullable indirect-dispatch targets.

## Revised estimate

The core null and live soundness proofs took a few hours, about 350 lines, and reused `dispatch_summary_core` directly. The main uncertainty that remains is integration repair.

| Part | Before N0 | Revised |
|---|---|---|
| Lean core definitions and soundness | 3–5 days (with repair) | done in N0 (about 0.5 day) |
| Lean integration: field, term, 36 matches with catch-all tightening, decoder, `decodeCallerAt_base`, closed forms, invariant repair | (included above) | 2–3 days |
| Kernel port and `nullable-summary` | 1–2 days | 1–2 days |
| Lowering, both checkers, premise accounting | 1–2 days | 1–2 days |
| Fixtures, controls, fault variants, S1-B harness | 2 days | 2 days |
| Gates and one complete release | 1 day | 1 day |
| **Total** | **9–13 days** | **≈ 7–10 days** |
