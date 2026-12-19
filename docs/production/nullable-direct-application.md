# Nullable direct provider application (M1.2): design for review

Status: design only. Nothing here is implemented. The Lean below is the proposed text; it has not been compiled.

## 0. Milestone record (frozen before this design)

- **Increments A, B and C are qualified as gates on frozen sources:**
  - gate A: direct calls 37/37;
  - gate B: 47/47;
  - gate C: entry conditions 50/50 and direct calls 47/47.
  - In each gate the regressions (dispatch source, E2, S2, S4, on_body) were unchanged.
- **Snapshot:** `~/.local/share/crust/evidence/s1-2026-12-18/frozen-a-c/`, holding:
  - `a-c.diff`, sha256 `7141f6a2…`;
  - `untracked.tgz`, sha256 `1e94c296…`;
  - `manifest.sha256`, 17 files, at HEAD `259e56c`.
- **Other evidence kept:** the gates, the superseded first runs `gateA-run1-superseded` and `gateB-run1-superseded`, and the production probe, all in the same directory.
- **Correction to increment A.** Only *synthetic* direct application was qualified: the callee `mark_owed` has a non-nullable path. Application of the actual S2 contract was **not** established.
- **S1 alternative A** (`req->_server_ctx == NULL`) is **conditionally verified** by the development probe, through both routes (native verified; reference verified with trust, Lean accepted). It is conditional on its premise Q1. It is not qualification evidence and not S1 coverage.
- **S1 alternative B** is **refused** with `CR902 embedded provider refused (not verified, or outside the summary model)`. The summary model admits only embedded providers with a live receiver, and S2's receiver (the reader) is nullable:
  - Lean `decodeCallerAt` has `guard !P.entryRootNullable`;
  - the kernel enforces the same at `reader.cpp:152`.
- **The production inventory is unchanged:**
  - S1 production coverage is not promoted;
  - F7 and C1–C3 are not promoted.

## 1. What is missing, precisely

S1 alternative B lowers to:

```
entry_root_nullable            -- the caller's receiver (req->_server_ctx->req.body_reader) may be null
block 0
  call 1 2 - - - none @619 1 1 -- conn_body_complete (S2), discarded result
block 1
  return
```

The caller is checked from two kinds of start:
- its live entry states (`entryStarts`);
- its null start (`nullRootStarts`: the root slot holds `.null`, and nothing is live).

The call is reached from both. There are two independent obstacles:
1. **Decoding.** S2's graph is `entry_root_nullable`, so `decodeCallerAt` refuses to embed it at all. This is the CR902.
2. **Application.** Even with the guard removed, `applicationAdmitted` requires `f.history.live e.root = some root`. The call therefore has no transition from the caller's null start, so the null alternative would fail.

S2 itself is verified for both of its alternatives:
- its live starts by `borrowedScalarProviderInvocation`;
- its null start by `nullRootInvocation`, under which every return leaves nothing live.

The live alternative is summarized by `summaryOf`. The null alternative is checked but **never summarized**. The extension summarizes it and applies it.

## 2. Design

### 2.1 Principles

**One application engine.** The live-receiver case is exactly the existing common application:
- `applicationAdmitted`;
- `dispatchStores` (with E1's `withEntry` child-state filter);
- `dispatchHistory`.

The engine is reached through an explicit summary rather than a `dispatchTargets` lookup. The null-receiver case applies only the provider's null-start result values. It does not change the store or the history, and it reuses `argumentOk`, `permissionOk` and `dispatchTarget`.

**Separate resolution from application.**
- Nullable providers are **direct targets only**: `directResolves`.
- They are kept out of `dispatchTargets`, so indirect dispatch can never resolve to one.
- `dispatchAdmitted` still requires a live receiver, so dispatch through a null receiver stays refused.

**A null receiver is not a live record with a null child.**
- The null case is selected only when the receiver slot holds `.null` **and** no lifetime of the root is live (`receiverNullAt`).
- The live case requires `applicationAdmitted`'s live root.
- The two conditions are mutually exclusive.
- E1's child-null and child-live classes are applied only inside the live case.

**Additive, statement-preserving.** The design uses a new `Term` constructor and a new `Program` field. Every existing statement about `.call`, `callAdmitted`, `dispatchTargets` and `decodeCaller` keeps its exact text (section 3).

### 2.2 Proposed definitions

```lean
-- M1.2: a qualified nullable-entry provider's contract: its live-receiver summary (exactly `summaryOf`), and the
-- result values of its null-receiver normal returns (from `nullRootStarts`, where nothing is premised or live).
structure NullableSummary where
  live : DispatchSummary
  nullValues : List (Option Int)
  deriving DecidableEq, Repr

-- Program: one new field (default empty: every existing program is unchanged)
  -- M1.2: qualified nullable-entry direct targets, by provider id (never dispatch targets)
  nullableTargets : List (Nat × NullableSummary) := []

-- Term: one new constructor (graph line `call_nullable RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO`)
  | callNullable (recv provider : Nat) (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int))
      (yes no : Nat)

def nullableSummaryOf (P : Program) : Option NullableSummary := do
  guard (P.entryRootNullable && P.receiver.isSome)          -- a borrowed provider whose root is nullable
  let live ← summaryOf P                                     -- its live starts: accepted, classes keyed by E1
  guard ((nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1)))   -- its null start: accepted
  let outs ← (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1))
  let vs := dedupKeys (outs.flatten.map (·.2))
  guard !vs.isEmpty                                          -- non-vacuous: the null start returns
  return ⟨live, vs⟩

-- The receiver is null here: the caller's root slot holds null and no lifetime of it is live.
def receiverNullAt (p : Program) (f : BlockValues) (recv : Nat) : Bool :=
  match p.entryRecord with
  | some e => e.root == recv && f.store[recv]? == some .null && (f.history.live e.root).isNone
  | none => false

-- The null-receiver application: the same permission, argument and result-handling checks as the live one; no
-- claim on a record (there is none); the fresh symbols are reserved but never bound.
def nullApplicationAdmitted (p : Program) (f : BlockValues) (N : NullableSummary) (recv : Nat) (args : List Nat)
    (fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match p.factsSlot with
  | some fs =>
    match f.store[fs]? with
    | some (.facts rows) =>
      receiverNullAt p f recv && permissionOk p N.live && (test.isNone || !N.live.void) &&
      fresh.length == N.live.entry.scalars.length && args.length == N.live.inputs.length &&
      (N.live.inputs.zip args).all (fun (x : (Nat × String) × Nat) => argumentOk p f N.live args rows x.1.1 x.1.2 x.2)
    | _ => false
  | none => false

def nullableCallAdmitted (p : Program) (f : BlockValues) (recv pr : Nat) (args : List Nat)
    (current fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match p.nullableTargets.lookup pr with
  | some N => directResolves p pr &&
      (nullApplicationAdmitted p f N recv args fresh test || applicationAdmitted p f N.live recv args current fresh test)
  | none => false

-- The null-receiver successors: one per null-start result value, routed by the test; the store is unchanged.
def nullCallStores (s : Store) (N : NullableSummary) (test : Option (Cmp × Int)) (yes no : Nat) : List Fact :=
  N.nullValues.map fun v => ⟨dispatchTarget test v yes no, s⟩

-- Refactor (definitional, extensionally equal): the common store application with the summary given.
def dispatchStoresWith (p : Program) (s : Store) (S0 : DispatchSummary) (current fresh : List Slot)
    (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) := do
  let S := withEntry S0 (childNullIn p s)
  let fs ← p.factsSlot
  let some (.facts rows) := s[fs]? | none
  guard (!S.classes.isEmpty && current.length == S.entry.scalars.length && fresh.length == S.entry.scalars.length)
  dispatchFacts p s S fs rows current fresh test yes no
-- dispatchStores p s provider … := do let S0 ← p.dispatchTargets.lookup provider; dispatchStoresWith p s S0 …
-- (likewise dispatchHistoryWith? / dispatchHistory: the same body with the summary given)

-- successors: the new arm (store-only: the null case is the root slot's binding; admission confirms the history)
  | .callNullable recv provider _ current fresh test yes no => do
    let N ← p.nullableTargets.lookup provider
    if (p.entryRecord.any (·.root == recv)) && s[recv]? == some .null then
      if N.nullValues.isEmpty then none else some (nullCallStores s N test yes no)
    else if fresh.all (fun k => (p.literals.lookup k).isNone) then
      dispatchStoresWith p s N.live current fresh test yes no
    else none

-- afterEffect (history): the null case leaves the history unchanged; the live case is the common history
  | .callNullable _ provider _ current fresh _ _ _ =>
    match p.nullableTargets.lookup provider, p.entryRecord with
    | some N, some e =>
      if (h.live e.root).isNone then h
      else {(h.dispatchHistoryWith? p outcome N.live current fresh).getD h with pending := h.pending}
    | _, _ => h

-- frameTargets: the new arm
  | .callNullable recv pr args cur fr test yes no =>
    if nullableCallAdmitted p f recv pr args cur fr test then
      successors p f.store (.callNullable recv pr args cur fr test yes no) else none

-- decodeCallerAt (definition change): a nullable provider is admitted only as a direct target, summarized by
-- nullableSummaryOf, and kept out of dispatchTargets.
def decodeCallerAt : Nat → String → Option Program
  | 0, source => decodeFunctionGraph source
  | d + 1, source => do
    let (callerLines, providers) ← splitEmbedded (source.splitOn "\n") 0 none [] [] []
    let p ← decodeFunctionGraph ("\n".intercalate callerLines)
    let targets ← providers.mapM fun (id, direct, ls) => do
      let P ← decodeCallerAt d ("\n".intercalate ls)
      if P.entryRootNullable then
        guard direct
        return (id, Sum.inr (← nullableSummaryOf P))
      else return (id, Sum.inl (← summaryOf P))
    guard ((targets.map (·.1)).eraseDups.length == targets.length)
    return {p with dispatchTargets := targets.filterMap (fun x => x.2.getLeft?.map (x.1, ·)),
                   nullableTargets := targets.filterMap (fun x => x.2.getRight?.map (x.1, ·)),
                   directTargets := (providers.filter (·.2.1)).map (·.1)}
```

**Other definitions.**
- `decodeFunctionGraph` parses `call_nullable`, with the same field rules as `call`.
- `decodeCaller`, the legacy flat decoder, is **unchanged**. Its guard stays, so it never yields a nullable target.
- `applicationAdmitted`, `callAdmitted`, `dispatchAdmitted`, `summaryOf` and `DispatchSummary` are **unchanged**.

**Wildcard arms.** There are 36 `Term` matches. Each gets an explicit `.callNullable` arm, wherever `.call` has one: lines 804, 6023, 6053, 6320, 8732, 8759, 9035, 11009, 11093, 13086, 14608 and 14636. Every match with a wildcard arm is audited, so the new constructor is never silently absorbed. The two that matter most:
- **The receiver well-formedness predicate (6023).** It requires `recv == e.root`, the exact caller-to-callee designation.
- **The successor list (6320).** It is `[yes, no]`.

## 3. Theorem statements

### 3.1 The one statement that must change

`decodeCallerAt_base` states that a decoded caller differs from its flat base in exactly `dispatchTargets` and `directTargets`. With `nullableTargets` it would be false.

Before:
```lean
theorem decodeCallerAt_base {d : Nat} {src : String} {p : Program} (h : decodeCallerAt d src = some p) :
    ∃ src0 p0, decodeFunctionGraph src0 = some p0 ∧
      ∃ ts ds, p = {p0 with dispatchTargets := ts, directTargets := ds}
```
After:
```lean
theorem decodeCallerAt_base {d : Nat} {src : String} {p : Program} (h : decodeCallerAt d src = some p) :
    ∃ src0 p0, decodeFunctionGraph src0 = some p0 ∧
      ∃ ts ds ns, p = {p0 with dispatchTargets := ts, directTargets := ds, nullableTargets := ns}
```

**The historical form is kept as a specialization.** Its conclusion is word for word the old one:
```lean
theorem decodeCallerAt_base_nonNullable {d : Nat} {src : String} {p : Program}
    (h : decodeCallerAt d src = some p) (nn : p.nullableTargets = []) :
    ∃ src0 p0, decodeFunctionGraph src0 = some p0 ∧
      ∃ ts ds, p = {p0 with dispatchTargets := ts, directTargets := ds}
```

**Consumers.** `decodeCallerAt_wf` and `decodeCallerAt_layout` change only in their proofs: they use only `p0`'s well-formedness, and `entryComposes` and `LayoutOk` do not read `nullableTargets`.

**No other existing theorem statement changes.**

### 3.2 Statements preserved verbatim (proof repair only, where the proof unfolds a changed definition)

- **Decoding:**
  - `decodeCallerAt_target`. It is still true: `dispatchTargets` holds only `Sum.inl` entries, from `summaryOf` of a program with `entryRootNullable = false`.
  - `decodeCaller_target`, `decodeCallerAt_wf`, `decodeCallerAt_layout`, `decodeCallerAt_flatChild`.
  - `decodeCallerNested_flat`. A flat source has no `direct` header, so a nullable provider is refused by both decoders. Otherwise `nullableTargets = []`, the default of `decodeFunctionGraph`'s result, as in `decodeCaller`.
  - `decodeFunctionGraph_targets`. An additive companion lemma gives `P.nullableTargets = []`.
- **Call and dispatch soundness:**
  - `call_summary_sound`, `callAdmitted_application`, `call_decoded_sound`, `call_closed_sound`;
  - `dispatch_summary_sound`, `dispatch_decoded_sound`, `dispatch_closed_sound`;
  - `dispatch_decoded_nested_sound`, `dispatch_closed_nested_sound`;
  - `application_summary_sound`, `dispatchHistory?_class`.

  All are about `.call` or `.dispatch` and `dispatchTargets`, whose meaning is unchanged. `dispatchStores` is unfolded through `dispatchStoresWith`, by the lemma `dispatchStores_with : dispatchStores p s pr … = (p.dispatchTargets.lookup pr).bind (dispatchStoresWith p s · …)`.
- **Admission:** `dispatchAdmitted_spec`, `_bridge`, `_iff`, `_eq`, `_layout`; `applicationAdmitted_layout`, `application_sizeBits`, `dispatch_sizeBits`.
- **Reachability and the null start:** `Reached.cellsOk`, `nullRootStarts_empty`, `nullRootStarts_premise_nothing`, `nullRootInvocation_sound`.
- **Every invariant lemma quantified over all terms or successors.** Each gets a new `.callNullable` case in its proof, discharged by the null-case frame lemmas below or by reduction to the `.call` case.

### 3.3 Additive theorems (new)

```lean
theorem nullableSummaryOf_spec {P N} (h : nullableSummaryOf P = some N) :
    P.entryRootNullable = true ∧ P.receiver.isSome = true ∧ summaryOf P = some N.live ∧
    (nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1)) = true ∧ N.nullValues ≠ [] ∧
    ∃ outs, (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) = some outs ∧
      N.nullValues = dedupKeys (outs.flatten.map (·.2))

-- One level down, for nullable targets (the companion of decodeCallerAt_target):
theorem decodeCallerAt_nullableTarget {d src p pr N} (h : decodeCallerAt (d + 1) src = some p)
    (t : p.nullableTargets.lookup pr = some N) :
    ∃ src' P, decodeCallerAt d src' = some P ∧ P.entryRootNullable = true ∧ nullableSummaryOf P = some N ∧
      pr ∈ p.directTargets

theorem nullableTargets_not_dispatch {d src p pr N} (h : decodeCallerAt d src = some p)
    (t : p.nullableTargets.lookup pr = some N) : p.dispatchTargets.lookup pr = none

-- Null receiver: every normal return of the provider's null alternative is applied, routed by its value, with the
-- caller's store unchanged (no resource, lifetime, record, child, fresh symbol or fact is produced).
theorem callNullable_null_sound {p P : Program} {N : NullableSummary} {F : BlockValues} {recv pr : Nat}
    {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence}
    (step : frameTargets p F (.callNullable recv pr argList cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isNull : receiverNullAt p F recv = true)
    (start : q ∈ nullRootStarts P) (ret : Returns (providerKind P) P q f r) :
    (⟨dispatchTarget test (outcomeInt _ r) yes no, F.store⟩ : Fact) ∈ out ∧ f.store.all vacant = true ∧
    ∀ x ∈ out, x.store = F.store

-- Live receiver: exactly call_summary_sound's conclusion, for the live summary (the common application).
theorem callNullable_live_sound
    {p P : Program} {N : NullableSummary} {F : BlockValues} {recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (step : frameTargets p F (.callNullable recv pr argList cur fr test yes no) = some out)
    (target : p.nullableTargets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isLive : receiverNullAt p F recv = false)
    (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (entryState : childNullIn P q.store = childNullIn p F.store)
    (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), N.live.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ N.live.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store N.live cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P N.live f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P N.live f envp) i = envc i

-- The decoded and closed forms (as call_decoded_sound / call_closed_sound, with the range conjunct in the live
-- case and the unchanged store, history and facts in the null case):
theorem callNullable_closed_sound … -- both cases, from decodeCallerAt (d+1) and Reached
-- Exclusivity: the two admissions never both hold, and a dispatch never admits a null receiver.
theorem nullApplication_excludes_live : nullApplicationAdmitted p f N recv args fr test = true →
    applicationAdmitted p f S recv args cur fr test = false
theorem dispatchAdmitted_live_receiver : dispatchAdmitted p f slot recv pr args cur fr test = true →
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root
```

`application_summary_sound` gets an additive generalization, `application_summary_sound_with`, over `dispatchStoresWith` with the summary given. The historical statement is derived from it unchanged, and `callNullable_live_sound` uses it. There is still one application proof.

### 3.4 Axioms

**Every new proof uses the same tactic vocabulary as M1.** That is `simp`, `omega`, case analysis, and the existing `mapM_option_mem` and `returnOutcomes_complete`. There is no `native_decide`, no `sorry`, and no new axiom.

**Release check.** The existing axiom audit (`#print axioms` over the audited theorem list) is extended to the new theorems. It must report exactly the historical set: `propext`, `Classical.choice`, `Quot.sound`.

**No trusted internal proof condition is introduced.** The null summary is derived from the provider's own checked null start; nothing about it is assumed.

## 4. Soundness argument

1. **Exhaustive coverage of nullable-provider normal returns.** A provider's normal returns come from its live starts or its null start.
   - Live: covered by `summaryOf`. Every live return's key is a class (`summaryKeys`, `returnOutcomes_complete`).
   - Null: by `returnOutcomes_complete` on each null start, every null return's value is in `outs`, hence in `N.nullValues`, since `dedupKeys` preserves membership (`mem_dedupKeys`).
   - `nullCallStores` emits a successor for every value in `N.nullValues`.
   - `nullableSummaryOf` refuses if any null start fails `nullRootInvocation`, or if `returnOutcomes` fails (fuel).
2. **Correct null/live receiver applicability.**
   - The callee's receiver is the caller's root slot (`recv == e.root`). The null case is admitted only under `receiverNullAt`: the store slot is null *and* no root lifetime is live. This is the caller's null-start state, which `nullRootStarts` constructs and which no operation can leave, because every root operation has no transition from null.
   - The live case is admitted only under `applicationAdmitted`, which needs the live root.
   - `nullApplication_excludes_live` makes the choice unique.
   - The caller's null state corresponds to the callee's null start: the callee premises nothing there beyond the scalar inputs' ranges, which `entryRanged` gives both sides.
3. **E1 child-state applicability.** It applies only in the live case, through the unchanged `withEntry S0 (childNullIn p s)` inside `dispatchStoresWith`. The live classes keep their `entryNull` keys from `summaryOf`. A null receiver never reaches it, because no child exists.
4. **Exact caller-to-callee path designation.** In the graph, the term requires `recv == e.root` (the 6023 predicate and `receiverNullAt`).
   - In the source, both checkers establish (M1's composition) that the callee's path from its formal 0 is the caller's path from the call's level: `c->req.body_reader` versus `req->_server_ctx` (level 1) then `req.body_reader`.
   - The value is the same: I1 and the path-step stability premises, and E2 refuses writes of path members.
   - So the callee's receiver is null exactly when the caller's is.
   - Both checkers also require the term's keyword to match the pinned callee's contract: `call_nullable` exactly when the callee's path is nullable (section 5).
5. **Receiver-dependent premise applicability.**
   - The callee's record premises (E1–E12) hold in its live alternative only. In the caller they are discharged by the caller's own E rows, which also hold in the caller's live alternative only.
   - In the null alternative they are inapplicable on both sides. The receipt records each such premise's disposition as "discharged in the live alternative by E_k; inapplicable in the null alternative (no record premised)".
   - P rows for the path steps above the receiver, W rows (member writes) and C rows (imports) apply in both alternatives. They are propagated unconditionally, as M1 does.
   - No premise is rendered as holding unconditionally when it holds only under the live receiver.
6. **Transitive trusted-premise preservation.** Unchanged from M1. Every callee premise is discharged, with its reason, or propagated, with provenance. The nested accounting recurses through `decodeCallerAt_nullableTarget` exactly as through `decodeCallerAt_target`.
7. **Resource and lifetime identity preservation.**
   - Null case: store and history are unchanged (`callNullable_null_sound`: `x.store = F.store`; `afterEffect` returns `h`). No allocation identity is created, retired or related.
   - Live case: identical to M1. The receiver keeps its lifetime. The child is preserved, replaced (a fresh lifetime installed and related) or null, per class.
8. **Frame preservation in both alternatives.**
   - Null: the whole store and history are unchanged; fresh symbols stay unbound; facts are unchanged.
   - Live: M1's `postEnv … i = envc i` for `i ∉ fr`, and `classStore` touches only the fresh symbols and the child slot.
9. **Range and initialized-prefix guarantees.**
   - Live: unchanged from M1. `rangeRows` holds after the call (`call_closed_sound`'s last conjunct), and the prefix evidence comes from `keptHistory`.
   - Null: none is produced, and every existing one is preserved because the store is unchanged.
10. **No manufactured resource guarantees in the null case.**
    - `nullCallStores` binds nothing.
    - `nullRootStarts_premise_nothing` gives the callee no live allocation at its start.
    - `nullRootInvocation` gives `f.store.all vacant` at every null return. The callee creates nothing that survives, so the caller is handed nothing.
11. **Nested direct calls.**
    - `nullableSummaryOf` of a caller that itself contains `call_nullable` is computed from that caller's own checked starts, where its inner call is admitted and applied by these rules.
    - `decodeCallerAt`'s structural recursion gives one level at a time.
    - The depth and occurrence limits are unchanged: 3 levels, 16 graphs.
12. **A verified nullable provider is not automatically composable.** Composition additionally needs, at the call:
    - direct resolution;
    - permission;
    - arguments;
    - the receiver's state, which selects exactly one case;
    - in the live case: claims, fresh symbols, entry premises, closure and the E1 agreement;
    - in source: both checkers' composition (record, path, keyword, declared writes and reads, and premise accounting).

    The guarantees are applied to the caller's actual state, never to the provider's.

## 5. Native implementation boundaries

**Kernel** (`src/kernel`; the port, at parity with the Lean definitions above):
- **`reader.cpp`:**
  - at line 152, allow `entryRootNullable` only for a `direct` header, and compute `nullableSummaryOf`;
  - parse `call_nullable`;
  - keep nullable targets out of `dispatchTargets`.
- **`kernel.cpp`:**
  - `nullableSummaryOf`, next to `summaryOf` (4172), reusing the existing null-root check (3333);
  - the `call_nullable` admission, successors and history, next to the call port (3897);
  - the dump (4377).
- **`driver.cpp`:** a `nullable-summary` subcommand, next to `dispatch-summary`, for evaluated evidence.

**Lean CLI** (model code, in `main`; the compiled-reference infrastructure is not touched): a `nullable-summary` subcommand mirroring the kernel's. The existing execution-mode differential then covers it without change.

**Lowering** (`lowering.hpp`): emit `call_nullable` when the pinned callee's verified graph is `entry_root_nullable`, read from its receipt. Otherwise emit `call` as today.

**Both correspondence checkers** (`allocator_correspondence.py`, `correspondence.cpp`), independently:
- the keyword must be `call_nullable` exactly when the callee's contract path is nullable;
- otherwise M1's existing call-term correspondence applies.

**Premise accounting** (both routes: `native_route.cpp` and its Python counterpart): the receiver-dependent dispositions of section 4.5.

**Untouched:**
- the compiled-reference build, identity and differential infrastructure;
- Keel;
- every non-nullable graph. Those graphs are byte-identical, so their receipts are too.

## 6. Qualification plan

**New synthetic fixtures** in `tests/contracts/dispatch_source`:
- **`peek_owed(SConn *c)`, a nullable provider.** Its path is `c->req.reader`, nullable. It returns 1 when the reader is null. Otherwise it writes `cut` and dispatches `feed`.
- **Callers** of `peek_owed`: from a nullable path, from a non-nullable path, and with child-nullable and child-live entry records.

**Permanent controls.** Each is refused or accepted by both routes for its intended reason. Source controls also go through each checker independently, with identical traces.

| # | Control | Expected |
|---|---|---|
| 1 | nullable provider, null receiver (caller's null start) | accepted; null successors only; store and history unchanged |
| 2 | nullable provider, live receiver, null child | accepted; only the `entryNull = true` classes applied |
| 3 | nullable provider, live receiver, live child | accepted; only the `entryNull = false` classes applied |
| 4 | non-nullable provider (`mark_owed`) called from a nullable caller with no null test | refused: `.call` has no transition from the null start |
| 5 | indirect dispatch through a null receiver (existing L3d control, kept) | refused |
| 6 | a nullable provider as a dispatch target, its id bound to an interface slot | refused: not in `dispatchTargets` |
| 7 | `call` emitted for a nullable callee, and `call_nullable` for a non-nullable one | refused by the kernel and Lean decoding or admission, and by both checkers |
| 8 | missing applicable outcome classes (fault build: drop a null value) | detected: native/Lean differential disagreement |
| 9 | incorrect receiver-state filtering (fault: apply live classes in the null state) | detected |
| 10 | incorrect child-state filtering (fault: skip `withEntry`) | detected |
| 11 | fabricated resource identity in the null case (fault: bind fresh symbols or a lifetime) | detected |
| 12 | null/live premise leakage: a receipt rendering a callee E row as unconditional | refused by the accounting check |
| 13 | an unaccounted imported premise (C row omitted from the caller's accounting) | refused |
| 14 | nested nullable direct application (`f → h(nullable) → peek_owed(nullable) → feed`) | accepted; summaries nested |
| 15 | historical non-nullable behavior | every existing release receipt, kernel graph and verdict byte-identical; `decodeCallerNested_flat` differential unchanged |

**Fault builds.** Controls 8–11 use the existing `crust-fault` build pattern: one injected fault per variant in the kernel port. Each must be caught by the Lean reference.

**Non-vacuity, kernel-checked and evaluated:**
- the `nullable-summary` subcommand, run by the kernel and by Lean on S2's graph and on the synthetic providers, prints identical summaries;
- for S2, `nullValues = [some 1]`, with its live E1 classes listed;
- the S1-B kernel graph is accepted, both from its null start (null successors) and from its live starts (the S2 classes, with buf_on_complete embedded beneath).

**Correspondence corruptions**, both checkers, identical traces: the keyword swapped, the provider id swapped, and the call removed.

**Release.** One complete immutable release-tier regression, with:
- the existing 60-second replay limit;
- the compiled-reference configuration;
- evidence archived.

## 7. Production target: S1 alternative B consuming S2's existing contract

**Unchanged inputs:**
- S2's contract;
- its pinned receipt (unit, graph and effective-contract digests);
- Keel.

**How the consumption works:**
- **Contract.** S1-B's contract carries:
  - path `[_server_ctx designates KlHttpConn accessor kl_http_request_conn, req.body_reader]`, nullable;
  - its condition, non-null;
  - the S2 pin at argument 1, with S2's reads and write declared at level 1.
- **Lowering.** Emits `call_nullable 1 2 … none @619 1 1`.
- **Kernel and Lean:**
  - embed S2 as a nullable direct target;
  - embed `buf_on_complete` beneath S2, as S2's own dispatch target, exactly as in S2's own receipt;
  - check S1-B's null start: S2's null value 1, discarded, then return with nothing live;
  - check its live starts: S2's E1 classes, including the owed and the dispatched outcomes.

**Premises.** S1-B's premises are:
- the path rows: P0 (`req`), P1 (`_server_ctx`, through the bound accessor), P2 (`req.body_reader`), P3 (receiver nullable);
- E1–E12 for the reader record (live alternative);
- W1 `body_complete_owed` and C1 `kl_http_conn_resumed_this_iteration`, both propagated from S2;
- I1, N1 and T1.

**No new trusted premise class is required.** Every row is of a kind already in S2's own receipt or M1's propagation. Alternative A's Q1 premise belongs to alternative A only.

**Increment D stays deferred** until A and B are each independently verified and qualified.

## 8. Effort estimate

| Part | Estimate |
|---|---|
| Lean definitions, decoder, parser, the 36 match arms | 1 day |
| Lean proofs: new theorems (3.3), the `decodeCallerAt_base` change, proof repairs in invariant lemmas | 3–5 days |
| Kernel port and `nullable-summary` (Lean and kernel) | 1–2 days |
| Lowering, both checkers, premise accounting | 1–2 days |
| Synthetic fixtures, controls, fault variants, S1-B harness | 2 days |
| Gate runs and one complete release (≈ 5.5 h of machine time) | 1 day |
| **Total** | **≈ 9–13 working days** |

**Main risk.** Proof repair in the lemmas quantified over all terms. Each is mechanical, but there are many.

## 9. Additional trusted premises

None proposed.

The null summary is derived from S2's checked null start, not assumed, and S1-B's premise rows are all of existing kinds. If the implementation finds that one is required, it will be reported before it is used.
