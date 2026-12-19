import ResourceCFG
import M1Witness
namespace CRust.ResourceCFG
namespace N0

/-! N0 feasibility gate for M1.2 (nullable direct provider application). Scratch only: the qualified model
(`ResourceCFG.lean`, unmodified, sha256 1c783e85…) is imported, not changed. The proposed `Program.nullableTargets`
field is a parameter `targets` here, and the proposed `Term.callNullable` arm of `frameTargets` / `successors` /
`afterEffect` is `nullableCallStep` / `nullableSuccessors` / `nullableCallHistory`; integrating them is mechanical. -/

-- A qualified nullable-entry provider's contract: its live-receiver summary (exactly `summaryOf`) and the result
-- values of its null-receiver normal returns.
structure NullableSummary where
  live : DispatchSummary
  nullValues : List (Option Int)
  deriving DecidableEq, Repr

def nullableSummaryOf (P : Program) : Option NullableSummary :=
  if P.entryRootNullable && P.receiver.isSome && (nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1))
  then
    match summaryOf P, (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) with
    | some live, some outs =>
      let vs := dedupKeys (outs.flatten.map (·.2))
      if vs.isEmpty then none else some ⟨live, vs⟩
    | _, _ => none
  else none

def receiverNullAt (p : Program) (f : BlockValues) (recv : Nat) : Bool :=
  match p.entryRecord with
  | some e => e.root == recv && f.store[recv]? == some .null && (f.history.live e.root).isNone
  | none => false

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

def nullableCallAdmitted (p : Program) (targets : List (Nat × NullableSummary)) (f : BlockValues) (recv pr : Nat)
    (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int)) : Bool :=
  match targets.lookup pr with
  | some N => directResolves p pr &&
      (nullApplicationAdmitted p f N recv args fresh test || applicationAdmitted p f N.live recv args current fresh test)
  | none => false

def nullCallStores (s : Store) (N : NullableSummary) (test : Option (Cmp × Int)) (yes no : Nat) : List Fact :=
  N.nullValues.map fun v => ⟨dispatchTarget test v yes no, s⟩

-- The common store application with the summary given (dispatchStores' body; see dispatchStores_with).
def dispatchStoresWith (p : Program) (s : Store) (S0 : DispatchSummary) (current fresh : List Slot)
    (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) := do
  let S := withEntry S0 (childNullIn p s)
  let fs ← p.factsSlot
  let some (.facts rows) := s[fs]? | none
  guard (!S.classes.isEmpty && current.length == S.entry.scalars.length && fresh.length == S.entry.scalars.length)
  dispatchFacts p s S fs rows current fresh test yes no

def nullableSuccessors (p : Program) (targets : List (Nat × NullableSummary)) (s : Store) (recv provider : Nat)
    (current fresh : List Slot) (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) := do
  let N ← targets.lookup provider
  if (p.entryRecord.any (·.root == recv)) && s[recv]? == some .null then
    if N.nullValues.isEmpty then none else some (nullCallStores s N test yes no)
  else if fresh.all (fun k => (p.literals.lookup k).isNone) then dispatchStoresWith p s N.live current fresh test yes no
  else none

-- The proposed frameTargets arm for `.callNullable`.
def nullableCallStep (p : Program) (targets : List (Nat × NullableSummary)) (f : BlockValues) (recv pr : Nat)
    (args : List Nat) (current fresh : List Slot) (test : Option (Cmp × Int)) (yes no : Nat) : Option (List Fact) :=
  if nullableCallAdmitted p targets f recv pr args current fresh test then
    nullableSuccessors p targets f.store recv pr current fresh test yes no
  else none

-- The common history application with the summary given (dispatchHistory?'s body; see dispatchHistory?_with).
def dispatchHistoryWith? (h : AllocationHistory) (p : Program) (outcome : Nat) (S0 : DispatchSummary)
    (current fresh : List Slot) : Option AllocationHistory := do
  let S := withEntry S0 (childNullAt p h)
  let cl ← S.classes[outcome / splitCount S]?
  let e ← p.entryRecord
  if S.consumes then h.consumedHistory e else h.keptHistory p S cl e current fresh

-- The proposed afterEffect arm for `.callNullable`.
def nullableCallHistory (h : AllocationHistory) (p : Program) (targets : List (Nat × NullableSummary))
    (outcome provider : Nat) (current fresh : List Slot) : AllocationHistory :=
  match targets.lookup provider, p.entryRecord with
  | some N, some e =>
    if (h.live e.root).isNone then h
    else {(dispatchHistoryWith? h p outcome N.live current fresh).getD h with pending := h.pending}
  | _, _ => h

/-! ### Refactor: the existing definitions are the `With` forms through their lookup (definitional). -/

theorem dispatchStores_with (p : Program) (s : Store) (pr : Nat) (cur fr : List Slot) (test : Option (Cmp × Int))
    (yes no : Nat) :
    dispatchStores p s pr cur fr test yes no =
      (p.dispatchTargets.lookup pr).bind (fun S0 => dispatchStoresWith p s S0 cur fr test yes no) := by
  unfold dispatchStores dispatchStoresWith
  cases p.dispatchTargets.lookup pr <;> rfl

theorem dispatchHistory?_with (h : AllocationHistory) (p : Program) (o pr : Nat) (cur fr : List Slot) :
    h.dispatchHistory? p o pr cur fr = (p.dispatchTargets.lookup pr).bind (fun S0 => dispatchHistoryWith? h p o S0 cur fr) := by
  unfold AllocationHistory.dispatchHistory? dispatchHistoryWith?
  cases p.dispatchTargets.lookup pr <;> rfl

/-! ### The summary -/

theorem nullableSummaryOf_spec {P : Program} {N : NullableSummary} (h : nullableSummaryOf P = some N) :
    P.entryRootNullable = true ∧ P.receiver.isSome = true ∧ summaryOf P = some N.live ∧
    (nullRootStarts P).all (nullRootInvocation P (P.blocks.length + 1)) = true ∧ N.nullValues ≠ [] ∧
    ∃ outs, (nullRootStarts P).mapM (returnOutcomes P (P.blocks.length + 1)) = some outs ∧
      N.nullValues = dedupKeys (outs.flatten.map (·.2)) := by
  unfold nullableSummaryOf at h
  split at h
  case isFalse => cases h
  rename_i g
  simp only [Bool.and_eq_true] at g
  split at h
  · rename_i live outs hl ho
    dsimp only at h
    split at h
    · cases h
    · rename_i ne
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨g.1.1, g.1.2, hl, g.2, ?_, outs, ho, rfl⟩
      intro hn; apply ne; simpa [List.map_flatten] using hn
  · cases h

/-! ### Null-return outcome coverage (separately from the frame): every null-receiver normal return's value is a
summarized null value. -/

theorem nullable_null_coverage {P : Program} {N : NullableSummary} {q : ExecutionPoint} {f : BlockValues}
    {r : (providerKind P).Evidence} (sum : nullableSummaryOf P = some N) (start : q ∈ nullRootStarts P)
    (ret : Returns (providerKind P) P q f r) : outcomeInt _ r ∈ N.nullValues := by
  obtain ⟨_, _, _, _, _, outs, houts, hvals⟩ := nullableSummaryOf_spec sum
  obtain ⟨o, ho, mo⟩ := mapM_option_some_of_mem houts q start
  have hm := returnOutcomes_complete ho ret
  rw [hvals]
  exact mem_dedupKeys (List.mem_map.mpr ⟨_, List.mem_flatten.mpr ⟨o, mo, hm⟩, rfl⟩)

/-! ### Null-receiver effect-freeness of the provider: its null start premises nothing (no live allocation, no
pending operation), and every null-receiver normal return retains nothing (`vacant`: no owner, bytes, sized or loan
binding), the criterion the model already uses for a provider that retains nothing. -/

theorem nullable_null_return_vacant {P : Program} {N : NullableSummary} {q : ExecutionPoint} {f : BlockValues}
    {r : (providerKind P).Evidence} (sum : nullableSummaryOf P = some N) (start : q ∈ nullRootStarts P)
    (ret : Returns (providerKind P) P q f r) :
    f.store.all vacant = true ∧ (∀ i, q.history.live i = none) ∧ q.history.pending = none := by
  obtain ⟨_, _, _, all, _⟩ := nullableSummaryOf_spec sum
  refine ⟨?_, nullRootStarts_premise_nothing start⟩
  have ok := List.all_eq_true.mp all q start
  rcases nullRootInvocation_sound ok with ⟨hv, path⟩ | ⟨hv, path⟩
  · have hk : providerKind P = .void := by simp [providerKind, hv]
    revert r; rw [hk]; intro r ret; exact path.returns ret
  · have hk : providerKind P = .scalar := by simp [providerKind, hv]
    revert r; rw [hk]; intro r ret; exact path.returns ret

/-! ### Receiver exclusivity, and the indirect-dispatch live-receiver requirement -/

theorem receiverNullAt_spec {p : Program} {f : BlockValues} {recv : Nat} (h : receiverNullAt p f recv = true) :
    ∃ e, p.entryRecord = some e ∧ e.root = recv ∧ f.store[recv]? = some .null ∧ f.history.live e.root = none := by
  unfold receiverNullAt at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    exact ⟨e, he, h.1.1, h.1.2, h.2⟩
  · cases h

theorem nullApplication_receiverNull {p f N recv args fr test}
    (h : nullApplicationAdmitted p f N recv args fr test = true) : receiverNullAt p f recv = true := by
  unfold nullApplicationAdmitted at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1
    · cases h
  · cases h

theorem applicationAdmitted_live {p f S recv args cur fr test}
    (h : applicationAdmitted p f S recv args cur fr test = true) :
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root := by
  obtain ⟨e, _, _, root, _, he, _, _, hroot, _⟩ := applicationAdmitted_bridge h
  exact ⟨e, root, he, hroot⟩

theorem null_excludes_live {p f N S recv args cur fr test}
    (h : nullApplicationAdmitted p f N recv args fr test = true) :
    applicationAdmitted p f S recv args cur fr test = false := by
  obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec (nullApplication_receiverNull h)
  cases ha : applicationAdmitted p f S recv args cur fr test
  · rfl
  · obtain ⟨e', root, he', hroot⟩ := applicationAdmitted_live ha
    rw [he] at he'; cases he'
    rw [hnone] at hroot; cases hroot

theorem dispatchAdmitted_live {p f slot recv pr args cur fr test}
    (h : dispatchAdmitted p f slot recv pr args cur fr test = true) :
    ∃ e root, p.entryRecord = some e ∧ f.history.live e.root = some root := by
  obtain ⟨_, e, _, _, root, _, _, he, _, _, hroot, _⟩ := dispatchAdmitted_bridge h
  exact ⟨e, root, he, hroot⟩

-- Indirect dispatch through a null receiver stays refused.
theorem null_receiver_no_dispatch {p f slot recv pr args cur fr test} (h : receiverNullAt p f recv = true) :
    dispatchAdmitted p f slot recv pr args cur fr test = false := by
  obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec h
  cases hd : dispatchAdmitted p f slot recv pr args cur fr test
  · rfl
  · obtain ⟨e', root, he', hroot⟩ := dispatchAdmitted_live hd
    rw [he] at he'; cases he'
    rw [hnone] at hroot; cases hroot

/-! ### Null-receiver application: coverage and abstract-frame preservation in the caller -/

-- Frame (independent of coverage): in the null case every successor carries the caller's store unchanged (its
-- bindings, resources and path facts), one per summarized null value, and the history is unchanged.
theorem nullable_null_frame {p : Program} {targets : List (Nat × NullableSummary)} {N : NullableSummary}
    {F : BlockValues} {recv pr : Nat} {args : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)}
    {yes no : Nat} {out : List Fact}
    (step : nullableCallStep p targets F recv pr args cur fr test yes no = some out)
    (target : targets.lookup pr = some N) (isNull : receiverNullAt p F recv = true) :
    out = nullCallStores F.store N test yes no ∧ ∀ x ∈ out, x.store = F.store := by
  obtain ⟨e, he, hroot, hnull, _⟩ := receiverNullAt_spec isNull
  unfold nullableCallStep at step
  split at step
  case isFalse => cases step
  unfold nullableSuccessors at step
  simp only [target, bind, Option.bind, he, Option.any_some, hroot, beq_self_eq_true, hnull, Bool.and_self,
    if_true] at step
  split at step
  · cases step
  · simp only [Option.some.injEq] at step
    subst step
    refine ⟨rfl, ?_⟩
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    rfl

theorem nullable_null_history {p : Program} {targets : List (Nat × NullableSummary)} {N : NullableSummary}
    {F : BlockValues} {recv pr o : Nat} {cur fr : List Slot}
    (target : targets.lookup pr = some N) (isNull : receiverNullAt p F recv = true) :
    nullableCallHistory F.history p targets o pr cur fr = F.history := by
  obtain ⟨e, he, _, _, hnone⟩ := receiverNullAt_spec isNull
  simp [nullableCallHistory, target, he, hnone]

-- Null-receiver soundness: every normal return of the provider's null alternative is applied (its routed successor
-- is a successor), the caller's abstract state (store, path facts, history) is unchanged, and the provider premised
-- nothing and retains nothing.
theorem nullable_null_sound {p P : Program} {targets : List (Nat × NullableSummary)} {N : NullableSummary}
    {F : BlockValues} {recv pr : Nat} {args : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)}
    {yes no o : Nat} {out : List Fact} {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence}
    (step : nullableCallStep p targets F recv pr args cur fr test yes no = some out)
    (target : targets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isNull : receiverNullAt p F recv = true)
    (start : q ∈ nullRootStarts P) (ret : Returns (providerKind P) P q f r) :
    (⟨dispatchTarget test (outcomeInt _ r) yes no, F.store⟩ : Fact) ∈ out ∧ (∀ x ∈ out, x.store = F.store) ∧
    nullableCallHistory F.history p targets o pr cur fr = F.history ∧
    f.store.all vacant = true ∧ (∀ i, q.history.live i = none) ∧ q.history.pending = none := by
  obtain ⟨hout, hframe⟩ := nullable_null_frame step target isNull
  refine ⟨?_, hframe, nullable_null_history target isNull, nullable_null_return_vacant sum start ret⟩
  rw [hout]
  exact List.mem_map.mpr ⟨_, nullable_null_coverage sum start ret, rfl⟩

theorem applicationAdmitted_ready {p f S recv args cur fr test}
    (h : applicationAdmitted p f S recv args cur fr test = true) : receiverReady p f = true := by
  unfold applicationAdmitted at h
  split at h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
      · cases h
    · cases h
  · cases h

theorem receiverReady_bytes {p f e} (h : receiverReady p f = true) (he : p.entryRecord = some e) :
    ∃ a k n, f.store[e.root]? = some (.bytes (some a) k n) := by
  unfold receiverReady at h
  rw [he] at h
  cases hl : p.integerRecord with
  | none => simp [hl] at h
  | some layout =>
    simp only [hl] at h
    cases hs : f.store[e.root]? with
    | none => simp [hs] at h
    | some b =>
      cases b with
      | bytes a k n =>
        cases a with
        | none => simp [hs] at h
        | some a => exact ⟨a, k, n, rfl⟩
      | _ => simp [hs] at h

/-! ### Live-receiver application: the existing common application soundness, reused (`dispatch_summary_core`
through the unchanged `applicationAdmitted`), for the live summary. -/

theorem nullable_live_sound
    {p P : Program} {targets : List (Nat × NullableSummary)} {N : NullableSummary} {F : BlockValues} {recv pr : Nat}
    {argList : List Nat} {cur fr : List Slot} {test : Option (Cmp × Int)} {yes no : Nat} {out : List Fact}
    {q : ExecutionPoint} {f : BlockValues} {r : (providerKind P).Evidence} {envc envp : Nat → Int}
    {rowsF rows : List GraphArithmetic.Row} {fs : Slot}
    (step : nullableCallStep p targets F recv pr argList cur fr test yes no = some out)
    (target : targets.lookup pr = some N) (sum : nullableSummaryOf P = some N)
    (isLive : receiverNullAt p F recv = false) (wfP : entryComposes P = true)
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
        ∀ i, i ∉ fr → postEnv envc fr (postVals P N.live f envp) i = envc i := by
  obtain ⟨_, borrowed, hsum, _⟩ := nullableSummaryOf_spec sum
  unfold nullableCallStep at step
  split at step
  case isFalse => cases step
  rename_i adm
  unfold nullableCallAdmitted at adm
  rw [target] at adm
  simp only [Bool.and_eq_true, Bool.or_eq_true] at adm
  have adm : applicationAdmitted p F N.live recv argList cur fr test = true := by
    rcases adm.2 with h | h
    · rw [nullApplication_receiverNull h] at isLive; cases isLive
    · exact h
  -- the null branch of the successors is not taken: the root slot is not null here (it holds the live record)
  obtain ⟨e, fs', rows', root, object, he, hfs', hrows', hroot, hobj, claims, fresh, _⟩ :=
    applicationAdmitted_bridge adm
  rw [hfs] at hfs'; cases hfs'
  rw [hrows] at hrows'; cases hrows'
  obtain ⟨nd, disj, freshWF, free⟩ := freshOk_spec fresh hrows
  have pslots : ∀ x ∈ N.live.entry.scalars, x.2 < P.slots.length ∧ P.literals.lookup x.2 = none :=
    entryComposes_scalars wfP (summary_declarations hsum).1
  have notNull : ((p.entryRecord.any (·.root == recv)) && F.store[recv]? == some .null) = false := by
    obtain ⟨a, k, n, hb⟩ := receiverReady_bytes (applicationAdmitted_ready adm) he
    rw [he]
    simp only [Option.any_some]
    cases hr : (e.root == recv)
    · simp
    · simp only [beq_iff_eq] at hr
      subst hr
      simp [hb]
  unfold nullableSuccessors at step
  simp only [target, bind, Option.bind, notNull, Bool.false_eq_true, if_false] at step
  split at step
  · unfold dispatchStoresWith at step
    simp only [hfs, bind, Option.bind, hrows] at step
    split at step
    · cases step
    · exact dispatch_summary_core hsum borrowed start ret entryState step nd disj free freshWF
        (claims_sameCur claims) pslots hc hf hp inst
  · cases step

end N0
end CRust.ResourceCFG
