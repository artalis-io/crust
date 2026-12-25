import Inventory
namespace CRust.ResourceCFG.First
open AllocationHistory
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Capacity 16 just installed, then a growth request of 32. The second
-- input uses the distinct live-zero entry interpretation, never a null.
def resize := Term.resizeChild 1 2 3 7 11 1 2
def nextPg := {pg 16 with
  blocks := [⟨[],resize⟩,⟨[.move 2 1,.storeValue 0 0 2 11],.edges [2]⟩,⟨[],.edges []⟩]
  entryRecord := some {ent with prefixPreserved := true}}
def first : ExecutionPoint := ⟨0,0,st liveB,seed 16,[],0⟩
def zeroH : AllocationHistory :=
  {emptyH with
    live := fun j => if j = 1 then some ⟨.incoming 1,none,none⟩ else emptyH.live j
    installed := fun j => if j = 1 then some (.incoming 0,⟨0,0⟩,.incoming 1) else none
    related := fun j => if j = 1 then some (.incoming 0,2) else none
    prefixBounds := fun a => if a = .incoming 1 then some [4] else none}
def liveZero : ExecutionPoint :=
  ⟨0,0,(st (.owner (some 3))).set 7 (.value 5),zeroH,[],0⟩
def pointFrame (q : ExecutionPoint) := frame q.store q.history
def step (q : ExecutionPoint) (j : Nat) : Option ExecutionPoint := do
  let ns ← allNextPoints nextPg q
  ns[j]?
def success (q : ExecutionPoint) : Option BlockValues := do
  let u ← step q 0
  let b ← nextPg.blocks[u.pc]?
  evaluateEffects nextPg u b.ops

def installed (q : ExecutionPoint) : Bool :=
  (success q).any fun f =>
    f.history.next == q.history.next+1 &&
    f.history.pending.isNone &&
    decide (f.store[1]? = some (.bytes (some 3) 10 0)) &&
    decide (f.store[2]? = some .empty) &&
    decide ((f.history.fieldEnv 0).map (·.cells) = some (cells 10).cells) &&
    decide (f.history.installed 1 = some (.incoming 0,⟨0,0⟩,.created q.history.next)) &&
    decide (f.history.related 1 = some (.incoming 0,2)) &&
    decide (f.history.prefixBounds (.created q.history.next) = some [4,10]) &&
    borrowHoldsReplacing nextPg f

def preserved (q : ExecutionPoint) : Bool :=
  (step q 1).any fun u =>
    u.pc == 2 && decide (u.store = q.store.set 2 .null) &&
    u.history.next == q.history.next &&
    decide ((u.history.live 1).map (·.identity) = (q.history.live 1).map (·.identity)) &&
    decide ((u.history.fieldEnv 0).map (·.cells) = (q.history.fieldEnv 0).map (·.cells)) &&
    borrowHoldsReplacing nextPg (pointFrame u)

theorem covered (q : ExecutionPoint) (ok : (allNextPoints nextPg q).isSome = true)
    (pc : q.pc = 0) : ∃ ns, allNextPoints nextPg q = some ns ∧ ns.map (·.pc) = [1,2] := by
  have b : nextPg.blocks[q.pc]? = some ⟨[],resize⟩ := by rw [pc]; rfl
  simp only [allNextPoints,b,bind, Option.some_bind,frameSuccessors] at ok ⊢
  cases ef : evaluateEffects nextPg q [] with
  | none => simp [ef] at ok
  | some f =>
    simp only [ef, Option.some_bind] at ok ⊢
    cases h : frameTargets nextPg f resize with
    | none => rw [h] at ok; contradiction
    | some fs =>
      have t := (resizeChild_frame h).2
      unfold successors at t
      simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at t
      obtain ⟨⟨a,b⟩,_,rfl⟩ := t
      exact ⟨_,rfl,rfl⟩

theorem noAutomaticPrefix : childBounds nextPg (frame (st liveB) (post 16)) ⟨1,2,true⟩ = none := by rfl
theorem noLegacyInstall : borrowHoldsLegacy (pg 16) (pointFrame first) = false := by rfl
theorem afterFirst : installed first = true := by decide +kernel
theorem afterFailure : preserved first = true := by decide +kernel
theorem zeroStillLive :
    liveZero.store[5]? = some (.range 0 0) ∧ liveZero.store[1]? = some (.owner (some 3)) ∧
    liveZero.history.live 1 = some ⟨.incoming 1,none,none⟩ ∧
    resizeChildAdmitted nextPg (pointFrame liveZero) 1 7 = true ∧
    childPositive nextPg (pointFrame liveZero) 1 true = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem zeroSuccess : installed liveZero = true := by decide +kernel
theorem zeroFailure : preserved liveZero = true := by decide +kernel

theorem wrongInstance : frameTargets nextPg (pointFrame first)
    (.resizeChild 1 2 0 7 11 1 2) = none := by decide +kernel
theorem wrongOldSymbol : frameTargets nextPg (pointFrame first)
    (.resizeChild 1 2 3 11 11 1 2) = none := by decide +kernel
theorem wrongProjection : successors (pg 16) (st .null)
    (.createSized 1 3 6 1 2 (some (0,⟨0,2⟩))) = none := by decide +kernel
theorem wrongCapacity :
    (resourceTransition (pg 16) (ready 16) (.storeValue 0 0 2 11)).any
      (fun p => !(borrowChildCurrent (pg 16) (frame p.1 p.2) ent)) = true := by decide +kernel
theorem lost : borrowHoldsReplacing nextPg (frame ((st liveB).set 1 .empty) (seed 16)) = false := by rfl
theorem duplicate : borrowHoldsReplacing nextPg (frame ((st liveB).set 2 liveB) (seed 16)) = false := by rfl
theorem clobbered : borrowHoldsReplacing nextPg
    (frame ((st liveB).set 3 (.designates 0)) (seed 16)) = false := by rfl

theorem pendingRetirement : (step first 0).any (fun u =>
    (u.history.live 1).isNone && decide ((u.history.live 2).map (·.identity) = some (.created 1)) &&
    decide (u.history.pending = some ⟨.incoming 0,1,.created 0,.created 1,3⟩)) = true := by decide +kernel
end CRust.ResourceCFG.First
