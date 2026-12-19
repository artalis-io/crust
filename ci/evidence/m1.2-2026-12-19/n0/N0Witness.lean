import N0
namespace CRust.ResourceCFG
namespace N0
namespace Witness
open M1Witness.Nested

/-! N0 non-vacuity (kernel-checked: `decide` and term proofs; no `native_decide`, no `sorry`).

The provider `wPn` is M1's nested callee `wPg` (a borrowed provider whose live path dispatches completion, its own
dispatch target) made nullable, with S2's shape: block 0 tests its root (`present 1 2 1`); the null branch returns
1, the live branch dispatches completion and returns 0. The caller `wCn` is M1's nested caller `wN` with a nullable
root, its target table `tg` binding id 1 to `nullableSummaryOf wPn`. Both soundness theorems are instantiated with
every hypothesis discharged: the null case from the caller's null start and the provider's null start, the live case
from the caller's live start and the provider's live start (through its own dispatch). -/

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

def wCn : Program := {wN with entryRootNullable := true}
def tg : List (Nat × NullableSummary) := [(1, wNS)]
theorem wtarget : tg.lookup 1 = some wNS := rfl

/-! The null case: the caller's null start, the provider's null start. -/
theorem hF0 : ((nullRootStarts wCn).head?.bind fun q => evaluateEffects wCn q []).isSome = true := by decide
def wF0 : BlockValues := ((nullRootStarts wCn).head?.bind fun q => evaluateEffects wCn q []).get hF0
theorem w_null_receiver : receiverNullAt wCn wF0 1 = true := by decide
theorem w_null_step : nullableCallStep wCn tg wF0 1 1 [] [] [] none 1 1 = some [⟨1, wF0.store⟩] := by decide
-- adversarial: without direct resolution the call is not admitted; a non-nullable `.call` has no null transition
theorem w_null_needs_direct :
    nullableCallStep {wCn with directTargets := []} tg wF0 1 1 [] [] [] none 1 1 = none := by decide
theorem w_null_call_refused : frameTargets wCn wF0 (.call 1 1 [] [] [] none 1 1) = none := by decide

-- receiver-root identity: a call naming another slot than the caller's root (here the child, slot 3) has no
-- transition, in the null state and in the live state
theorem w_wrong_receiver_null : nullableCallStep wCn tg wF0 3 1 [] [] [] none 1 1 = none := by decide
-- the null value routes by the result test: with `== 1`, the null return (value 1) goes to `yes` (block 1)
theorem w_null_routed : nullableCallStep wCn tg wF0 1 1 [] [] [] (some (.eq, 1)) 1 0 = some [⟨1, wF0.store⟩] := by
  decide
-- coverage is load-bearing, separately from the frame: a tampered summary omitting the actual null value (claiming
-- 0) keeps the store unchanged yet routes only to `no` (block 0), so the provider's actual null return (value 1,
-- routed to block 1) is not among its successors
theorem w_tampered_coverage :
    nullableCallStep wCn [(1, {wNS with nullValues := [some 0]})] wF0 1 1 [] [] [] (some (.eq, 1)) 1 0 =
      some [⟨0, wF0.store⟩] := by decide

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
    nullableCallHistory wF0.history wCn tg 0 1 [] [] = wF0.history ∧
    wpret.1.store.all vacant = true ∧ (∀ i, wp0.history.live i = none) ∧ wp0.history.pending = none :=
  nullable_null_sound (p := wCn) (P := wPn) (targets := tg) (o := 0) w_null_step wtarget wsum w_null_receiver
    (List.mem_of_mem_head? (Option.eq_some_of_isSome hp0)) w_null_returns

/-! The live case: the caller's live start, the provider's live start (present → dispatch → return 0). -/
theorem hF1 : ((entryStarts wCn).head?.bind fun q => evaluateEffects wCn q []).isSome = true := by decide
def wF1 : BlockValues := ((entryStarts wCn).head?.bind fun q => evaluateEffects wCn q []).get hF1
theorem w_live_receiver : receiverNullAt wCn wF1 1 = false := by decide
theorem hOut1 : (nullableCallStep wCn tg wF1 1 1 [] [] [] none 1 1).isSome = true := by decide
def wOut1 : List Fact := (nullableCallStep wCn tg wF1 1 1 [] [] [] none 1 1).get hOut1
theorem w_live_successors : wOut1.length = 1 := by decide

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

theorem w_wrong_receiver_live : nullableCallStep wCn tg wF1 3 1 [] [] [] none 1 1 = none := by decide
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
  nullable_live_sound (p := wCn) (P := wPn) (targets := tg) (F := wF1) (recv := 1) (pr := 1) (argList := [])
    (cur := []) (fr := []) (test := none) (yes := 1) (no := 1) (envc := fun _ => 0) (envp := fun _ => 0)
    (Option.eq_some_of_isSome hOut1) wtarget wsum w_live_receiver (by decide)
    (List.mem_of_mem_head? (Option.eq_some_of_isSome hq0)) (by decide) w_live_returns
    (Option.eq_some_of_isSome hfs1) hrows1 (holds_of_check (by decide)) rfl
    (premises_of (by decide) (by decide)) (fun _ _ _ _ h => by simp at h)

end Witness
end N0
end CRust.ResourceCFG
