import ResourceCFG
import M1Witness
namespace CRust.ResourceCFG
namespace M12Witness
open M1Witness.Nested

/-! M1.2 non-vacuity (kernel-checked: `decide` and term proofs; no `native_decide`, no `sorry`).

The provider `wPn` is M1's nested callee `wPg` (a borrowed provider whose live path dispatches completion, its own
dispatch target) made nullable, in S2's shape: block 0 tests its root (`present 1 2 1`); the null branch returns 1,
the live branch dispatches completion and returns 0. The caller `wCn` is M1's nested caller `wN` with a nullable root
whose block 0 is `call_nullable 1 1`, its nullable target 1 being `nullableSummaryOf wPn`. Both soundness theorems
are instantiated with every hypothesis discharged (the null case from the caller's and the provider's null starts,
the live case from their live starts, through the provider's own dispatch); adversarial terms have no transition;
a nested chain (a caller → `wHn` nullable → `wPn` nullable) is evaluated at both receiver states. -/

def lit (z : Int) : Exit := .scalar (CInt.Expr.literal { signed := true, bits := 32, rank := 3 } z)
def wPn : Program := {wPg with entryRootNullable := true, blocks := [
  { ops := [], term := .present 1 2 1 },
  { ops := [], term := .ret (lit 1) },
  { ops := [], term := .dispatch 8 1 1 [] [] [] none 3 3 },
  { ops := [], term := .ret (lit 0) }]}

theorem hsum : (nullableSummaryOf wPn).isSome = true := by decide
def wNS : NullableSummary := (nullableSummaryOf wPn).get hsum
theorem wsum : nullableSummaryOf wPn = some wNS := Option.eq_some_of_isSome hsum
theorem w_nullValues : wNS.nullValues = [some 1] := by decide
-- the live summary is exactly M1's summary of the non-nullable provider (the null test changes no live class)
theorem w_live_is_m1 : summaryOf wPg = some wNS.live := by decide
-- a non-nullable provider has no nullable summary; a nullable one no plain one through the decoder's guard
theorem w_nonNullable_refused : nullableSummaryOf wPg = none := by decide

def wTerm : Term := .callNullable 1 1 [] [] [] none 1 1
def wCn : Program :=
  { wN with
    entryRootNullable := true
    directTargets := [1]
    dispatchTargets := []
    nullableTargets := [(1, wNS)]
    blocks := [{ ops := [], term := wTerm }, { ops := [], term := .ret (lit 0) }] }
theorem wtarget : wCn.nullableTargets.lookup 1 = some wNS := rfl

/-! The null case: the caller's null start, the provider's null start. -/
theorem hF0 : ((nullRootStarts wCn).head?.bind fun q => evaluateEffects wCn q []).isSome = true := by decide
def wF0 : BlockValues := ((nullRootStarts wCn).head?.bind fun q => evaluateEffects wCn q []).get hF0
theorem w_null_receiver : receiverNullAt wCn wF0 1 = true := by decide
theorem w_null_step : frameTargets wCn wF0 wTerm = some [⟨1, wF0.store⟩] := by decide
-- adversarial: without direct resolution, through `.call` (the nullable target is no dispatch target), or naming
-- another slot than the caller's root (receiver-root identity), there is no transition
theorem w_null_needs_direct : frameTargets {wCn with directTargets := []} wF0 wTerm = none := by decide
theorem w_null_plain_call_refused : frameTargets wCn wF0 (.call 1 1 [] [] [] none 1 1) = none := by decide
theorem w_wrong_receiver_null : frameTargets wCn wF0 (.callNullable 3 1 [] [] [] none 1 1) = none := by decide
theorem w_null_dispatch_refused : frameTargets wCn wF0 (.dispatch 8 1 1 [] [] [] none 1 1) = none := by decide
-- the null value routes by the result test: with `== 1` the null return (value 1) goes to `yes` (block 1)
theorem w_null_routed : frameTargets wCn wF0 (.callNullable 1 1 [] [] [] (some (.eq, 1)) 1 0) = some [⟨1, wF0.store⟩] := by
  decide
-- coverage is load-bearing, separately from the frame: a tampered summary omitting the actual null value (claiming
-- 0) keeps the store unchanged yet routes only to `no` (block 0), missing the provider's actual return (to block 1)
theorem w_tampered_coverage :
    frameTargets {wCn with nullableTargets := [(1, {wNS with nullValues := [some 0]})]} wF0
      (.callNullable 1 1 [] [] [] (some (.eq, 1)) 1 0) = some [⟨0, wF0.store⟩] := by decide
-- the receiver-root identity check of the program's well-formedness covers `call_nullable` (entryComposes)
theorem w_composes : entryComposes wCn = true := by decide
theorem w_composes_wrong_receiver :
    entryComposes {wCn with blocks := [{ ops := [], term := .callNullable 3 1 [] [] [] none 1 1 },
      { ops := [], term := .ret (lit 0) }]} = false := by decide

theorem hp0 : (nullRootStarts wPn).head?.isSome = true := by decide
def wp0 : ExecutionPoint := (nullRootStarts wPn).head?.get hp0
theorem hpn : (allNextPoints wPn wp0).isSome = true := by decide
def wpn : List ExecutionPoint := (allNextPoints wPn wp0).get hpn
theorem hp1 : (wpn.find? (·.pc == 1)).isSome = true := by decide
def wp1 : ExecutionPoint := (wpn.find? (·.pc == 1)).get hp1
theorem hpret : (evaluateOutcomeAt (providerKind wPn) wPn wp1 []).isSome = true := by decide
def wpret : BlockValues × (providerKind wPn).Evidence := (evaluateOutcomeAt (providerKind wPn) wPn wp1 []).get hpret
theorem hpend : (allNextPoints wPn wp1).isNone = true := by decide
theorem w_null_returns : Returns (providerKind wPn) wPn wp0 wpret.1 wpret.2 :=
  .next (Option.eq_some_of_isSome hpn) (List.mem_of_find?_eq_some (Option.eq_some_of_isSome hp1))
    (.here (Option.eq_some_of_isSome hpret) (Option.isNone_iff_eq_none.mp hpend))

theorem w_null_sound :
    (⟨dispatchTarget none (outcomeInt _ wpret.2) 1 1, wF0.store⟩ : Fact) ∈ [(⟨1, wF0.store⟩ : Fact)] ∧
    (∀ x ∈ [(⟨1, wF0.store⟩ : Fact)], x.store = wF0.store) ∧
    wF0.history.afterEdge wCn 0 wTerm = wF0.history ∧
    wpret.1.store.all vacant = true ∧ (∀ i, wp0.history.live i = none) ∧ wp0.history.pending = none :=
  callNullable_null_sound (p := wCn) (P := wPn) (o := 0) w_null_step wtarget wsum w_null_receiver
    (List.mem_of_mem_head? (Option.eq_some_of_isSome hp0)) w_null_returns

/-! The live case: the caller's live start, the provider's live start (present → dispatch → return 0). -/
theorem hF1 : ((entryStarts wCn).head?.bind fun q => evaluateEffects wCn q []).isSome = true := by decide
def wF1 : BlockValues := ((entryStarts wCn).head?.bind fun q => evaluateEffects wCn q []).get hF1
theorem w_live_receiver : receiverNullAt wCn wF1 1 = false := by decide
theorem hOut1 : (frameTargets wCn wF1 wTerm).isSome = true := by decide
def wOut1 : List Fact := (frameTargets wCn wF1 wTerm).get hOut1
theorem w_live_successors : wOut1.length = 1 := by decide
theorem w_wrong_receiver_live : frameTargets wCn wF1 (.callNullable 3 1 [] [] [] none 1 1) = none := by decide

theorem hq0 : (entryStarts wPn).head?.isSome = true := by decide
def wq0 : ExecutionPoint := (entryStarts wPn).head?.get hq0
theorem hqn : (allNextPoints wPn wq0).isSome = true := by decide
def wqn : List ExecutionPoint := (allNextPoints wPn wq0).get hqn
theorem hq1 : (wqn.find? (·.pc == 2)).isSome = true := by decide
def wq1 : ExecutionPoint := (wqn.find? (·.pc == 2)).get hq1
theorem hqm : (allNextPoints wPn wq1).isSome = true := by decide
def wqm : List ExecutionPoint := (allNextPoints wPn wq1).get hqm
theorem hq2 : (wqm.find? (·.pc == 3)).isSome = true := by decide
def wq2 : ExecutionPoint := (wqm.find? (·.pc == 3)).get hq2
theorem hqret : (evaluateOutcomeAt (providerKind wPn) wPn wq2 []).isSome = true := by decide
def wqret : BlockValues × (providerKind wPn).Evidence := (evaluateOutcomeAt (providerKind wPn) wPn wq2 []).get hqret
theorem hqend : (allNextPoints wPn wq2).isNone = true := by decide
theorem w_live_returns : Returns (providerKind wPn) wPn wq0 wqret.1 wqret.2 :=
  .next (Option.eq_some_of_isSome hqn) (List.mem_of_find?_eq_some (Option.eq_some_of_isSome hq1))
    (.next (Option.eq_some_of_isSome hqm) (List.mem_of_find?_eq_some (Option.eq_some_of_isSome hq2))
      (.here (Option.eq_some_of_isSome hqret) (Option.isNone_iff_eq_none.mp hqend)))

theorem hfs1 : wCn.factsSlot.isSome = true := by decide
def wfs : Slot := wCn.factsSlot.get hfs1
theorem hrS : (factsOf wF1.store[wfs]?).isSome = true := by decide
def wrows : List GraphArithmetic.Row := (factsOf wF1.store[wfs]?).get hrS
theorem hrows1 : wF1.store[wfs]? = some (.facts wrows) := by decide

theorem w_live_sound :
    ∃ cl ∈ wNS.live.classes, cl.value = outcomeInt _ wqret.2 ∧ childOutcomeAt wPn wqret.1 = some cl.child ∧
      ∃ st plain combo, classStore wCn wF1.store wNS.live cl [] = some st ∧
        (⟨dispatchTarget none cl.value 1 1, st.set wfs (.facts (wrows ++ plain ++ combo))⟩ : Fact) ∈ wOut1 ∧
        GraphArithmetic.Holds (wrows ++ plain ++ combo)
          (postEnv (fun _ => 0) [] (postVals wPn wNS.live wqret.1 (fun _ => 0))) ∧
        ∀ i, i ∉ ([] : List Slot) → postEnv (fun _ => 0) [] (postVals wPn wNS.live wqret.1 (fun _ => 0)) i = 0 :=
  callNullable_live_sound (p := wCn) (P := wPn) (F := wF1) (recv := 1) (pr := 1) (argList := [])
    (cur := []) (fr := []) (test := none) (yes := 1) (no := 1) (envc := fun _ => 0) (envp := fun _ => 0)
    (Option.eq_some_of_isSome hOut1) wtarget wsum w_live_receiver (by decide)
    (List.mem_of_mem_head? (Option.eq_some_of_isSome hq0)) (by decide) w_live_returns
    (Option.eq_some_of_isSome hfs1) hrows1 (holds_of_check (by decide)) rfl
    (premises_of (by decide) (by decide)) (fun _ _ _ _ h => by simp at h)

/-! Nested: `wHn` is itself nullable and calls `wPn` with `call_nullable` (null start: `wPn`'s null case, then
returns 0; live start: `wPn`'s live case). Its nullable summary is computed through its own checked starts, where the
inner call is applied by the same rules; a caller applies `wHn`'s summary at both receiver states. -/
def wHn : Program :=
  { wPn with
    directTargets := [1]
    dispatchTargets := []
    nullableTargets := [(1, wNS)]
    blocks := [{ ops := [], term := .callNullable 1 1 [] [] [] none 1 1 }, { ops := [], term := .ret (lit 0) }] }
theorem hHsum : (nullableSummaryOf wHn).isSome = true := by decide
def wHS : NullableSummary := (nullableSummaryOf wHn).get hHsum
theorem w_nested_nullValues : wHS.nullValues = [some 0] := by decide
def wFn : Program := {wCn with nullableTargets := [(1, wHS)]}
theorem w_nested_null : frameTargets wFn wF0 wTerm = some [⟨1, wF0.store⟩] := by decide
theorem w_nested_live : ((frameTargets wFn wF1 wTerm).map List.length) = some 1 := by decide

end M12Witness
end CRust.ResourceCFG
