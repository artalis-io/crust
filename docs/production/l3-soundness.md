# L3 modular summary soundness: the closed chain

Status: **proved in Lean (`formal/lean/ResourceCFG.lean`, section `ModularSoundness`), proof-only in this phase;
non-vacuity established; returned for review, nothing committed.** This is the L3 final invariant closure. It
supersedes the earlier versions of this document; their records are kept in §9 and §10.

## 1. The closed chain

`dispatch_closed_sound` states the chain from decoding to the successor store:

```
decodeCaller source = some p                 the caller, decoded with its embedded providers
Reached p q                                  a caller state reachable from its starts (entry or null root)
evaluateEffects p q b.ops = some F           the dispatch block's frame
frameTargets p F (.dispatch …) = some out    the admitted transition
  ⇒ ∃ a decoded provider P, summaryOf P = some S, and for every applicable verified normal return f of P:
     the instantiated successor is in out; its path facts hold under the caller's valuation extended at the
     fresh symbols; every other slot keeps its value; and every range binding of the successor store holds.
```

Its internal side conditions are all discharged inside the proof:

| Side condition | Discharged by | Kind |
|---|---|---|
| target, facts slot and rows, receiver cells, claims, fresh symbols | `dispatchAdmitted_bridge`, `claimsOk_spec`, `freshOk_spec`, `freshOk_empty` | executable admission |
| the provider is a decoded, well-formed graph; no exit record | `decodeCaller_target`, `decodeFunctionGraph_wf`, `exportComposes_noExit` | graph well-formedness |
| the caller is well-formed | `decodeCaller_wf` | graph well-formedness |
| every return is admissible and in a class; summary entry, layout, width | `summary_covers`, `summaryOf_spec` | provider acceptance |
| **U1** layout identity (`hlay`) | `decodeFunctionGraph_layout`, `entryComposes_sizeMembers`, `layoutMember_self` | graph well-formedness |
| **U2** width compatibility (`bitsEq`) | `Reached.cellsOk`, `evaluateEffects_cellsOk`, `dispatch_sizeBits` | admission + reachable transitions |
| **U3** positive literal extent (`rangeOk`) | `provider_returns_rangeOk`, `positiveKey_literal` | provider acceptance + reachable transitions |

None is a trusted premise.

## 2. U1 to U3

**U1: layout identity.**
- The decoder sets a record layout only in `recordHeader`, which guards `valid`.
- Every other decoded line keeps the layout (`decodeLine_ok`, over each decoder helper). So every decoded
  graph's layout is valid (`decodeFunctionGraph_layout`).
- A valid layout's member offsets strictly increase (`valid_offsets_lt`), so a member is the first of its offset
  and kind (`layoutMember_self`).
- The provider's entry scalars are members of its layout (`entryComposes_sizeMembers`).

**U2: width compatibility.**
- In every reachable caller state, a record cell holds a symbol only at a member that is an unsigned integer of
  the caller's size width (`CellsOk`). This holds:
  - at the entry starts (entry scalars, by the caller's `entryComposes`) and at the null-root starts (nothing
    live);
  - through every instruction (`executionHistory_cellsOk`): only `store_value` writes a symbol, and it guards a
    size member; every other writer stores an integer, pointer, descriptor or function, or moves, retires or
    forgets whole objects;
  - through every edge (`afterEdge_cellsOk`): a dispatch rewrites only the provider's scalar members, which
    admission's claims require to hold symbols already.
- At an admitted dispatch:
  - the claimed cells are caller size members;
  - admission's layout equality (`dispatchAdmitted_layout`, compared through the derived `BEq`) makes them the
    provider's members;
  - the provider's members have its width (`entryComposes_sizeMembers`).

  So the widths agree whenever the provider has scalars (`dispatch_sizeBits`).

**U3: positive literal extent.**
- In every store a well-formed provider reaches, no range binding is on an extent literal (`RangeOk`). This
  holds:
  - at the entry starts (entry scalars and inputs are non-literal by `entryComposes`);
  - through every instruction (`apply_rangeOk`): only checked arithmetic writes a range, on a `symbolFree`
    result; the token input needs an export, which a provider has not;
  - through every terminator (`frameTargets_rangeOk`): narrowing writes only non-literals; a dispatch's fresh
    symbols are non-literal by Gap A's check.
- So when `positiveKey` accepts a literal key, it does so through the literal's own value
  (`positiveKey_literal`).

## 3. Remaining semantic premises

The only premises left are semantic, about valuations of an applicable execution:

| Premise | Meaning |
|---|---|
| `hc` | The caller's path facts hold under the caller's valuation. |
| `rangesC` | The caller's range bindings hold under it. |
| `hp` | The provider's exit premises (`ExitPremises`: its path facts, ranges, relations and conditional relations) hold under the provider's valuation at this return. |
| `inst` | The provider's valuation agrees with the caller's on the entry symbols. |
| `ret`, `start`, `borrowed` | The return is an actual verified normal return of a borrowed provider from one of its entry starts. |

There is no C-to-IR theorem (Gap C), and nothing here says that a concrete C execution produces such
valuations. Three things stay distinct:
- formal-model soundness (this document);
- source correspondence (the two independent checkers);
- concrete implementation guarantees (outside the model).

## 4. Non-vacuity

A theorem whose hypotheses are impossible proves nothing; this was the defect of the earlier
`dispatch_replace_extent` (§9). Non-vacuity is now the release-tier check
`contracts/dispatch-nonvacuity` (`tests/contracts/dispatch/nonvacuity/qualification.py`) with two kinds of evidence, kept distinct.

**Kernel-checked witnesses** (`formal/lean/L3Witness.lean`):
- Each witness applies a principal theorem to hand-built admitted return states. Every hypothesis is
  established by `decide`, with no `native_decide`; axioms are `propext` and `Quot.sound` only.
- The provider program is decoded from a graph and printed as a term.
- `w_replace_extent`: `dispatch_replace_extent` at an admitted replacement whose captured extent key is an extent
  literal (16), the U3 literal case. `w_value` shows the bound is not trivial: the fresh symbol's value is 16,
  and a false variant (15) is rejected.
- `w_ranges_retained`, `w_ranges_replaced`, `w_ranges_null`: `dispatch_ranges_sound` for the three outcome
  classes.
- `w_child_bindings`: the three successor stores bind the child as the outcomes say: the fresh extent, the kept
  lifetime, null.

**Evaluated evidence** (`NonVacuity.lean`, Lean's interpreter on the compiled model; it trusts the compiled model):
- **Coverage:**
  - the production `on_body` dispatch (Keel `ee63966`; kernel graph `b5182f44…`, digest-checked against the
    receipt; provider `buf_on_data`);
  - the suite caller dispatching `buf_on_data` then `buf_on_complete`;
  - every reachable admitted dispatch: 1 and 5;
  - every provider return, found by following `Returns`' two constructors: 112 returns.
- **Internal hypotheses:** every internal hypothesis of `dispatch_closed_sound` and its companions holds at
  every return, including U1 to U3, admission, well-formedness, classes, the successor in `out`, the replacement
  index and the prefix.
- **Outcomes covered:**
  - production `on_body`: replaced, retained (-1), retained (0);
  - suite caller: those three, plus retained and null from `buf_on_complete`.
- **Semantic premises:** for every outcome class, the evaluator finds valuations satisfying `hc`, `rangesC`, `hp`
  and `inst`.

**Why not more in the kernel.** The kernel cannot evaluate the whole pipeline:
- graph decoding uses Lean's `String` functions;
- the Fourier–Motzkin search behind every non-constant entailment uses `Std.Range` loops.

Both are well-founded recursion, which the kernel does not reduce. Making them kernel-evaluable would change
the executable model and is not done.

**A finding, fixed proof-only.**
- The review found the principal theorems vacuous for providers without a facts slot. They required
  `exitFacts P f = some rowsF`, which is `none` when a provider has no path facts. That covers the production
  `buf_on_complete` and `buf_on_error`, the only providers with a null-child outcome.
- The hypothesis is now `closureFacts P f = rowsF`. `closureFacts` is the model's own default (`exitFacts … |>.getD
  []`), and the new hypothesis is weaker than the old one.
- All six statements and both composites were changed this way. No executable semantics changed.

## 5. Gaps A to D

- **A, closed (executable, previous phase).** Fresh symbols must not be extent literals (Lean `freshOk`, native
  admission `(11)`, permanent control).
- **B, closed.** Every internal side condition is discharged (§1); U1 to U3 are proved (§2).
- **C, outside scope.** No C-to-IR theorem.
- **D, closed.** `dispatch_ranges_sound`: whole-store ranges.

## 6. Theorem and axiom inventory

`ResourceCFG` has 659 theorems:
- 444 historical, with unchanged statements; the 356 audited historical axiom sets are unchanged;
- 215 added in L3, using only `propext` and `Quot.sound`. There is no `sorryAx` and no `Classical.choice`.
- Three constructive replacements avoid historical lemmas that use `Classical.choice`. For example, an
  instruction's store is read from `resourceTransition`'s definition rather than through
  `resourceTransition_projects`.

## 7. Changes in this phase

- **New:** U1 to U3 and their invariants, and `Reached` (caller states reachable from the entry starts or the
  null-root starts).
- **Composite:** `dispatch_closed_sound`.
- **Changed hypotheses (new L3 theorems only, never historical):**
  - `dispatch_replace_extent` and `dispatch_ranges_sound` take `rangeOk : RangeOk P f.store` in place of
    `lit : ∀ k' n, P.literals.lookup k' = some n → 0 < n`;
  - `dispatch_ranges_sound` takes `bitsEq : S.entry.scalars ≠ [] → p.sizeBits = P.sizeBits` in place of
    `p.sizeBits = P.sizeBits`;
  - six statements take `closureFacts P f = rowsF` in place of `exitFacts P f = some rowsF` (§4).

  Each replacement is weaker than, or provable from, the old premise in every admitted state.
- **No executable change.** The model's definitions and the native kernel are untouched in this phase.

## 8. Exact statements

`ResourceCFG.lean:17535`
```lean
theorem dispatch_closed_sound
    {source : String} {p : Program} {q : ExecutionPoint} {b : Block} {F : BlockValues}
    {slot recv pr : Nat} {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat}
    {out : List Fact} {S : DispatchSummary} {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCaller source = some p) (reach : Reached p q) (hb : p.blocks[q.pc]? = some b)
    (hF : evaluateEffects p q b.ops = some F)
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) (rangesC : GraphArithmetic.Holds (rangeRows p F.store) envc) :
    ∃ src P, decodeFunctionGraph src = some P ∧ summaryOf P = some S ∧
      ∀ (q' : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q' ∈ entryStarts P → Returns (providerKind P) P q' f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            (∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i) ∧
            GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P S f envp))
```

`ResourceCFG.lean:16543`
```lean
theorem dispatch_decoded_sound
    {source : String} {p : Program} {F : BlockValues} {slot recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact} {S : DispatchSummary}
    {fs : Slot} {rows : List GraphArithmetic.Row} {envc : Nat → Int}
    (dec : decodeCaller source = some p)
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc) :
    ∃ src P, decodeFunctionGraph src = some P ∧ summaryOf P = some S ∧
      ∀ (q : ExecutionPoint) (f : BlockValues) (r : (providerKind P).Evidence) (envp : Nat → Int)
        (rowsF : List GraphArithmetic.Row),
        P.receiver.isSome = true → q ∈ entryStarts P → Returns (providerKind P) P q f r →
        closureFacts P f = rowsF → ExitPremises P f.store rowsF envp →
        (∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
          envp x.2 = GraphArithmetic.value (slotRow p c) envc) →
        ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
          ∃ st plain combo, classStore p F.store S cl fr = some st ∧
            (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
            GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
            ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i
```

`ResourceCFG.lean:15422`
```lean
theorem dispatch_summary_sound
    {p P : Program} {S : DispatchSummary} {F : BlockValues} {slot recv pr : Nat} {argList : List Nat}
    {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (step : frameTargets p F (.dispatch slot recv pr argList cur fr test yes no) = some out)
    (target : p.dispatchTargets.lookup pr = some S)
    (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true) (wfP : entryComposes P = true)
    (start : q ∈ entryStarts P) (ret : Returns (providerKind P) P q f r)
    (hfs : p.factsSlot = some fs) (hrows : F.store[fs]? = some (.facts rows))
    (hc : GraphArithmetic.Holds rows envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc) :
    ∃ cl ∈ S.classes, cl.value = outcomeInt _ r ∧ childOutcomeAt P f = some cl.child ∧
      ∃ st plain combo, classStore p F.store S cl fr = some st ∧
        (⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩ : Fact) ∈ out ∧
        GraphArithmetic.Holds (rows ++ plain ++ combo) (postEnv envc fr (postVals P S f envp)) ∧
        ∀ i, i ∉ fr → postEnv envc fr (postVals P S f envp) i = envc i
```

`ResourceCFG.lean:16337`
```lean
theorem dispatch_ranges_sound
    {p P : Program} {S : DispatchSummary} {cl : OutcomeClass} {s st : Store} {fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {rowsF : List GraphArithmetic.Row} {l : IntegerRecordLayout} {e : EntryRecord}
    (hs : classStore p s S cl fr = some st) (he : p.entryRecord = some e) (keep : S.consumes = false)
    (nd : fr.Nodup) (freshEmpty : ∀ k ∈ fr, s[k]? = some .empty)
    (freshWF : ∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none)
    (rangesC : GraphArithmetic.Holds (rangeRows p s) envc)
    (hdecl : P.entryRecord = some S.entry) (noExit : P.exitRecord = none) (hint : P.integerRecord = some l)
    (hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1)
    (adm : returnAdmissible P f = true) (child : childOutcomeAt P f = some cl.child)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (bitsEq : S.entry.scalars ≠ [] → p.sizeBits = P.sizeBits) (rangeOk : RangeOk P f.store) :
    GraphArithmetic.Holds (rangeRows p st) (postEnv envc fr (postVals P S f envp))
```

`ResourceCFG.lean:16258`
```lean
theorem dispatch_replace_extent
    {P : Program} {S : DispatchSummary} {fr : List Slot} {f : BlockValues} {envc envp : Nat → Int}
    {rowsF : List GraphArithmetic.Row} {c : EntryChild} {j : Nat} {k : Slot}
    (hdecl : P.entryRecord = some S.entry) (hc : S.entry.child = some c) (adm : returnAdmissible P f = true)
    (rep : childOutcomeAt P f = some .replace) (hj : capIndex S = some j) (nd : fr.Nodup) (hk : fr[j]? = some k)
    (rangeOk : RangeOk P f.store)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp) :
    1 ≤ postEnv envc fr (postVals P S f envp) k
```

`ResourceCFG.lean:15461`
```lean
theorem dispatch_fresh_range
    {P : Program} {S : DispatchSummary} {fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {rowsF : List GraphArithmetic.Row} {l : IntegerRecordLayout} {j : Nat} {k : Slot}
    {x : Nat × Slot}
    (hdecl : P.entryRecord = some S.entry) (noExit : P.exitRecord = none) (hint : P.integerRecord = some l)
    (hlay : ∀ y ∈ S.entry.scalars, layoutMember l l y.1 = some y.1)
    (adm : returnAdmissible P f = true)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp)
    (nd : fr.Nodup) (hk : fr[j]? = some k) (hx : S.entry.scalars[j]? = some x) :
    0 ≤ postEnv envc fr (postVals P S f envp) k ∧ postEnv envc fr (postVals P S f envp) k ≤ sizeMax P
```

`ResourceCFG.lean:15492`
```lean
theorem dispatch_prefix_sound
    {p P : Program} {S : DispatchSummary} {cl : OutcomeClass} {cur fr : List Slot} {f : BlockValues}
    {envc envp : Nat → Int} {rowsF : List GraphArithmetic.Row} {m k : Nat}
    (hdecl : P.entryRecord = some S.entry) (adm : returnAdmissible P f = true) (declared : S.entry.initialized = some m)
    (hpost : postSymbol S cl cur fr m = some k)
    (unch : ∀ m ∈ cl.unchanged, m ∈ unchangedAt P f) (nd : fr.Nodup) (disj : ∀ k ∈ fr, k ∉ cur)
    (freshWF : ∀ k ∈ fr, k < p.slots.length ∧ p.literals.lookup k = none)
    (sameCur : ∀ (j1 j2 : Nat) (x1 x2 : Nat × Slot), S.entry.scalars[j1]? = some x1 → S.entry.scalars[j2]? = some x2 →
      x1.1 = x2.1 → cur[j1]? = cur[j2]?)
    (pslots : ∀ x ∈ S.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none)
    (inst : ∀ (j : Nat) (x : Nat × Slot) (c : Slot), S.entry.scalars[j]? = some x → cur[j]? = some c →
      envp x.2 = GraphArithmetic.value (slotRow p c) envc)
    (hf : closureFacts P f = rowsF) (hp : ExitPremises P f.store rowsF envp) :
    ∃ rl c, memberRow P f S.entry m = some rl ∧ S.entry.child = some c ∧
      GraphArithmetic.value (slotRow p k) (postEnv envc fr (postVals P S f envp)) = GraphArithmetic.value rl envp ∧
      ((f.store[c.slot]? = some .null ∧ GraphArithmetic.value rl envp ≤ 0) ∨
       ∃ bs, childBounds P f c = some bs ∧ ∀ r ∈ bs, GraphArithmetic.value rl envp ≤ GraphArithmetic.value r envp)
```

`ResourceCFG.lean:16924`
```lean
theorem decodeFunctionGraph_layout {source : String} {P : Program} (h : decodeFunctionGraph source = some P) :
    LayoutOk P
```

`ResourceCFG.lean:16613`
```lean
theorem layoutMember_self {r : IntegerRecordLayout} (v : r.valid = true) {m : Nat} (hm : m < r.members.length) :
    layoutMember r r m = some m
```

`ResourceCFG.lean:16928`
```lean
theorem entryComposes_sizeMembers {P : Program} {e l} (h : entryComposes P = true) (he : P.entryRecord = some e)
    (hl : P.integerRecord = some l) :
    ∀ x ∈ e.scalars, ∃ mm ty, l.members[x.1]? = some mm ∧ mm.kind = .int ty ∧ ty.signed = false ∧
      P.sizeBits = some ty.bits
```

`ResourceCFG.lean:17412`
```lean
inductive Reached (p : Program) : ExecutionPoint → Prop
  | start {q} : q ∈ entryStarts p → Reached p q
  | nullStart {q} : q ∈ nullRootStarts p → Reached p q
  | step {q q' ns} : Reached p q → allNextPoints p q = some ns → q' ∈ ns → Reached p q'
```

`ResourceCFG.lean:17417`
```lean
theorem Reached.cellsOk {p : Program} {q : ExecutionPoint} (wf : entryComposes p = true) (r : Reached p q) :
    CellsOk p q.history
```

`ResourceCFG.lean:17474`
```lean
theorem dispatch_sizeBits {p P : Program} {S : DispatchSummary} {F : BlockValues} {slot recv pr args cur fr test}
    (cells : CellsOk p F.history) (adm : dispatchAdmitted p F slot recv pr args cur fr test = true)
    (target : p.dispatchTargets.lookup pr = some S) (sum : summaryOf P = some S) (borrowed : P.receiver.isSome = true)
    (wfP : entryComposes P = true) (ne : S.entry.scalars ≠ []) : p.sizeBits = P.sizeBits
```

`ResourceCFG.lean:16225`
```lean
theorem provider_returns_rangeOk {kind : ReturnKind} {P : Program} {q : ExecutionPoint} {f r} {e l}
    (wf : entryComposes P = true) (he : P.entryRecord = some e) (hl : P.integerRecord = some l)
    (noExit : P.exitRecord = none) (start : q ∈ entryStarts P) (ret : Returns kind P q f r) : RangeOk P f.store
```

`ResourceCFG.lean:16210`
```lean
theorem positiveKey_literal {p : Program} {s : Store} {k : Slot} (ok : RangeOk p s) (pk : positiveKey p s k = true) :
    ∀ n, p.literals.lookup k = some n → 0 < n
```

`ResourceCFG.lean:17508`
```lean
theorem decodeCaller_wf {source : String} {p : Program} (h : decodeCaller source = some p) : entryComposes p = true
```

`ResourceCFG.lean:17517`
```lean
theorem freshOk_empty {p : Program} {f : BlockValues} {fs : Slot} {cur fr : List Slot}
    (h : freshOk p f fs cur fr = true) : ∀ k ∈ fr, f.store[k]? = some .empty
```

`ResourceCFG.lean:16515`
```lean
theorem decodeCaller_target {source : String} {p : Program} {pr : Nat} {S : DispatchSummary}
    (h : decodeCaller source = some p) (t : p.dispatchTargets.lookup pr = some S) :
    ∃ src P, decodeFunctionGraph src = some P ∧ P.entryRootNullable = false ∧ summaryOf P = some S
```

`ResourceCFG.lean:16489`
```lean
theorem decodeFunctionGraph_wf {source : String} {P : Program} (h : decodeFunctionGraph source = some P) :
    entryComposes P = true ∧ exportComposes P = true
```

`ResourceCFG.lean:16493`
```lean
theorem exportComposes_noExit {P : Program} {e} (h : exportComposes P = true) (he : P.entryRecord = some e) :
    P.exitRecord = none
```

## 9. History: corrections in the previous version

- **`dispatch_replace_extent` was vacuous.** It took `bounds : ∀ k', k' < P.slots.length`, which no finite
  program satisfies, so the theorem as previously reported was vacuous. It is replaced by a version with no
  bound hypothesis: the range row reads the same unit row as the symbol. That version rests on
  `positiveKey_sound` without a bound.
- **Weaker hypotheses.** The theorem's hypotheses `snd` (distinct scalar members) and `callerSlots` (current
  symbols bounded and non-literal) are no longer needed:
  - entries of one member share one current symbol (`claims_sameCur`);
  - the instantiation premise reads a current symbol through its row (`slotRow`), so a literal current symbol
    is its constant.
- **Main theorem.** `dispatch_summary_sound` is now stated from the executable transition. The valuation-level
  statement is `dispatch_summary_core`.

## 10. Qualification record

All runs used:
- Lean 4.19.0 (installed toolchain) and clang 22.1.8;
- the model source `da408677…`;
- the native build of the previous phase. No native source changed in this phase.

No executable artifact or source changed during any counted run. This section was written afterwards, a
documentation-only change. The working tree otherwise equals the qualified snapshot byte for byte.

**Formal audit.**
- `ResourceCFG` compiles with no `sorry`.
- Statements: 444 historical statements unchanged, 0 removed, 215 added.
- Axioms: the 356 audited historical axiom sets are unchanged. The new theorems use only `propext` and
  `Quot.sound`; there is no `sorryAx` and no `Classical.choice`.
- Non-vacuity audit (`tests/contracts/dispatch/nonvacuity/qualification.py`): passed.
  - 6 kernel witnesses, with axioms `propext` and `Quot.sound` only.
  - Evaluated evidence: 112 provider returns at 6 admitted dispatches (production `on_body` and the suite
    caller), covering retained, replaced and null outcomes.
  - Every internal hypothesis holds, and every outcome class has valuations satisfying the semantic premises.

**Focused qualification: passed.** It used the sanitized build. The artifact and source fingerprints were
unchanged before and after, and the load average was 7 to 10.
- Self-contained `formal` and `contracts` groups: 86 passed, 0 failed, 0 blocked.
- Platform: 6 passed, 0 failed, 0 blocked.
  - checks run: `production-keel-closure`, `production-keel-alignment`, `production-keel-borrowed`,
    `byte-copy`, `dispatch-source`, `production-keel-dispatch`;
  - dispatch graph cases 30/30, dispatch source cases 35/35, correspondence controls 15/15, production dispatch
    checks 25/25.
- The non-vacuity audit was run in the same fingerprint window.

**Environment pre-check (not a release result).**
- The six cases that timed out in the previous release replay `accepted` in 41 to 42 s each under the unchanged
  60-second limit, at load average 8.7.
- `platform/dispatch-source` alone passed 35/35.
- The unrelated workloads on the machine were left running; none were stopped.

**Complete release regression: passed, 111 passed, 0 failed, 0 blocked.**
- Run with `ci/release-pinned.sh` on an immutable snapshot (`ROOT=/private/tmp/crust-release-l3f`, 12 459 s).
- Load average: 16 at the start, 12 at the end, on 10 cores.
- Integrity:
  - build rc 0;
  - artifact and source fingerprints unchanged after qualification (`artifacts-final`, `source-final` rc 0);
  - snapshot manifest unchanged;
  - the four external pins (Keel `10fad338`, Keel alignment `ee63966d`, bitnet `ab9e8e86`, otto `ad177d22`) clean
    and at their revisions before and after.
- Results in the run:
  - dispatch graph cases 30/30, dispatch source cases 35/35, production dispatch checks 25/25;
  - the archived receipts compare as before: raw-byte equal, except `buf_on_data` v1, equal after the authorized
    normalization.
- The replay limit is the existing 60 seconds; no acceptance criterion changed.
- The previous release's failure (110/111) and its diagnostic runs are kept below as history.

**Registration of the non-vacuity check (L3 final acceptance).**
- The audit is registered as the release-tier check `contracts/dispatch-nonvacuity`, as authorized. The release
  inventory is now 112 checks.
- The registered check was qualified on its own through the qualification runner, against the same model
  source, with the source fingerprint unchanged: 1 passed, 0 failed, 0 blocked.
- These are two separate results: the complete 111/111 release above, and the separately qualified 112th check.
  They are not one uninterrupted 112/112 local release, and no new complete local release was run for the
  registration.

### History: L3 admission and soundness bridge closure (previous phase)

All runs used Lean 4.19.0 (installed toolchain), clang 22.1.8 and the model source `a7206aa8…`
(`ResourceCFG.lean` with this chain). No executable artifact or source changed during any counted run; this
section was written afterwards (a documentation-only change).

**Formal audit.**
- `ResourceCFG` compiles with no `sorry`.
- The statement audit: 444 historical statements unchanged, 0 removed, 106 added.
- The axiom audit: the 356 audited historical axiom sets are unchanged; the new theorems use only `propext`
  and `Quot.sound`. There is no `sorryAx` and no `Classical.choice`.

**Focused qualification: passed.** It used the sanitized build, with the artifact and source fingerprints
unchanged before and after.
- Self-contained `formal` and `contracts` groups: 86 passed, 0 failed, 0 blocked.
- Platform:
  - checks run: `production-keel-closure`, `production-keel-alignment`, `production-keel-borrowed`,
    `byte-copy`, `dispatch-source`, `production-keel-dispatch`;
  - 6 passed, 0 failed, 0 blocked;
  - dispatch graph cases 30/30, including the Gap A control;
  - dispatch source cases 35/35;
  - correspondence controls 15/15;
  - production dispatch checks 25/25.
- The production `on_body` receipt is unchanged against the committed one: status, graph digests, premises,
  ensures, providers, reference and controls.
- Archived receipts: equal in raw bytes, except `buf_on_data` (version 1), which equals the committed
  receipt after the authorized size-wording normalization.

**Complete release regression: failed (110 passed, 1 failed, 0 blocked).** It was run with
`ci/release-pinned.sh` on an immutable snapshot (`ROOT=/private/tmp/crust-release-l3d`, 18 089 s).
- Integrity:
  - build rc 0;
  - the artifact and source fingerprints are unchanged after qualification (`artifacts-final`,
    `source-final` rc 0);
  - the snapshot manifest is unchanged;
  - the four external pins were clean and at their revisions before and after.
- **The failure:** `platform/dispatch-source`, 29 of 35 cases.
  - Native verified six accepted cases (unit A pinned, the caller's own static, the shared header without
    skew, and the three access-path cases).
  - The Lean reference returned `unsupported` for all six because its replay
    (`lean --run … invocation`) exceeded the fixed 60-second limit (`witness.py`, `replay_invocation`).
  - The 15 correspondence controls passed.
- **Diagnosis (not a requalification; nothing counted as a pass).**
  - Load: the machine's load average was 25 to 38 throughout, on 10 cores.
  - Two diagnostic runs of `platform/dispatch-source` alone, against the same build and snapshot,
    reproduced the same six timeouts (29/35 each). Two earlier attempts were blocked at startup and ran
    nothing: one had a misconfigured path, and one used a timing wrapper, which the qualification refuses
    by design.
  - Captured from the run, the six replayed graphs return `accepted` from the current model when given no
    time limit, in 41 to 54 s each.
  - The model from the previous phase takes the same time on the same graphs (42 s and 41 s, against 41 s
    and 54 s). So the L3 closure's additions did not slow the replay. The six are the heaviest replays
    (a caller with an embedded provider), and under this load they run near or past the fixed limit.
- **Unresolved.** No passing release exists for this snapshot. Options:
  - a release rerun when the machine is less loaded;
  - an authorized change to the replay's time limit, which would need a new snapshot.

  Neither has been done.

## 11. Completion and error dispatch extensions (E1, E2)

[l3-completion-results.md](l3-completion-results.md) has the full account. `ResourceCFG` now has 668 theorems
(659 before).

**E1, entry-conditioned summaries.**
- **Representation.** Classes record their provider entry state (`OutcomeClass.entryNull`). A dispatch applies
  `withEntry S (childNullIn p s)`, which is the identity for consuming summaries.
- **Completeness.** `withEntry_complete` states that every normal return from an entry with the caller's child state
  is covered.
- **Invariance.** `dispatchRelations_withEntry`, `claimsOk_withEntry`, `splitCount_withEntry` and
  `classStore_withEntry` keep U1–U3, the bridges and the ranges unchanged.
- **Changed statements.** Eight L3 statements (`dispatch_summary_core`, `dispatch_summary_sound`, the decoded and
  closed composites, and four summary lemmas) gain the entry-state hypothesis. The new admission conjunct discharges
  it, and no historical statement changes.

**E2, member-disjoint writes.**
- **No executable change.** A declared member write emits no operation, so the model's definitions are unchanged.
- **The lemma behind the checkers' test.** `MemberWrites.load_store_disjoint` and `load_storeAll_disjoint` prove
  that the test both checkers apply to the configured layout (`disjointRanges`) preserves the path member's bytes.
  `load_store_overlap` shows the test is necessary.
- **Premised, not proved.** Separation from other objects and writability (the W rows) are premises.

**S2 conditions.** They use the existing nondeterministic `Term.edges`, with no new semantics. The imported call's
contract (C rows) is a trusted premise.

**Axioms.** The 571 previously audited axiom sets are unchanged. The new theorems use `propext` and `Quot.sound`
(or nothing); there is no `sorryAx` and no new `Classical.choice`.

**Non-vacuity.**
- Kernel witnesses: `w_entry_live`, `w_entry_null`, `w_entry_keeps`, `w_e2_s4` and `w_e2_overlap`.
- Evaluated evidence: filtered by entry state, with all hypotheses holding.
