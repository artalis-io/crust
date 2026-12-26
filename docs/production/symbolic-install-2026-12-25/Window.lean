import Symbolic
namespace CRust.ResourceCFG.Symbolic
open First AllocationHistory L1
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

-- A linear trace certificate, outside the resource state. The fresh
-- ticket is owned exactly once. No PendingReplacement.old is fabricated.
def sealedH := doneH.withPrefix fun a =>
  if a = .created 0 then some [4] else doneH.prefixBounds a
def finished := frame movedS sealedH
theorem zeroSeed : doneH.prefixBounds (.created 0) = none ∧
    finished.store[4]? = some (.range 0 0) ∧ finished.store[1]? = some (.bytes (some 3) 6 0) ∧
    sealedH.prefixBounds (.created 0) = some [4] ∧
    sealedH.live = doneH.live ∧ sealedH.related = doneH.related ∧ sealedH.installed = doneH.installed :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pendingOwner : issued.live 1 = none ∧ issued.live 2 = some ⟨.created 0,none,none⟩ ∧
    issued.next = 1 ∧ issued.installed 1 = none ∧ hold.store[1]? = some .null ∧
    hold.store[2]? = some (.bytes (some 3) 6 0) ∧ permitted hold.store 2 false = true ∧
    borrowHoldsReplacing p (pointFrame hold) = false := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def sole (h : AllocationHistory) (slot : Nat) :=
  h.Unique ∧ h.Bounded ∧ (∀ i, (h.live i).map LiveAllocation.identity =
    if i = 0 then some (.incoming 0) else if i = slot then some (.created 0) else none) ∧
  h.next = 1

theorem count {h : AllocationHistory} {s : Nat} (n : h.next = 1)
    (ids : ∀ i, (h.live i).map LiveAllocation.identity =
      if i = 0 then some (.incoming 0) else if i = s then some (.created 0) else none) : sole h s := by
  have shape : ∀ i a, h.live i = some a →
      (i = 0 ∧ a.identity = .incoming 0) ∨ (i = s ∧ a.identity = .created 0) := by
    intro i a ha
    have e := ids i
    rw [ha] at e
    change some a.identity = _ at e
    split at e
    · exact Or.inl ⟨by assumption,Option.some.inj e⟩
    · split at e
      · exact Or.inr ⟨by assumption,Option.some.inj e⟩
      · contradiction
  refine ⟨?_,?_,ids,n⟩
  · intro i j a b hi hj eq
    rcases shape i a hi with ⟨x,y⟩|⟨x,y⟩ <;> rcases shape j b hj with ⟨u,v⟩|⟨u,v⟩ <;> simp_all
  · intro i a k hi eq
    rcases shape i a hi with ⟨_,y⟩|⟨_,y⟩ <;> simp_all

theorem linear : sole issued 2 ∧ sole movedH 1 ∧ sole bound 1 ∧ sole sealedH 1 := by
  refine ⟨count rfl ?_,count rfl ?_,count rfl ?_,count rfl ?_⟩
  all_goals
    intro i
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i <;> rfl

theorem metadata : movedH.next = bound.next ∧ movedH.pending = bound.pending ∧
    movedH.prefixBounds = bound.prefixBounds ∧ movedH.contentEpoch = bound.contentEpoch ∧
    (∀ i, movedH.related i = bound.related i) ∧
    (∀ i, i ≠ 1 → movedH.installed i = bound.installed i) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
  · intro i ne
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => contradiction
      | succ i => cases i <;> rfl

-- Events observable at the source boundary. Only a complete trace
-- discharges the obligation. No other effects, returns or exports.
inductive Event where
  | put (receiver member temp child : Nat) (id : AllocationName)
  | cap (member symbol : Nat)
  | other | leave | give
  deriving DecidableEq
def put := Event.put 0 0 2 1 (.created 0)
def cap := Event.cap 2 6
inductive Completes : ExecutionPoint → List Event → BlockValues → Prop
  | install (raw : resourceTransition p (pointFrame hold) (.move 2 1) = some (movedS,movedH))
    (sim : ∀ i, movedH.live i = bound.live i)
    (directEdge : allNextPoints (project direct) before =
      some [⟨1,1,movedS,bound,[],0⟩,⟨2,1,before.store,emptyH,[],0⟩])
    (write : resourceTransition p (frame movedS bound) capWrite = some (movedS,doneH))
    (zero : movedS[4]? = some (.range 0 0))
    (endOk : borrowHoldsReplacing p finished = true) :
    Completes hold [put,cap] finished

theorem complete : Completes hold [put,cap] finished :=
  .install moveOk sameOwner fusion capacity rfl rfl
theorem strict {q trace f} (h : Completes q trace f) :
    q = hold ∧ trace = [put,cap] ∧ f = finished ∧ sole f.history 1 ∧
    f.history.installed 1 = some (.incoming 0,⟨0,0⟩,.created 0) ∧
    f.history.related 1 = some (.incoming 0,2) ∧ f.history.fieldEnv 0 = some (cells 6) := by
  cases h
  exact ⟨rfl,rfl,rfl,linear.2.2.2,rfl,rfl,rfl⟩
def rejected (t : List Event) := ∀ f, ¬ Completes hold t f
theorem wrongTrace {t} (ne : t ≠ [put,cap]) : rejected t :=
  fun _ h => ne (strict h).2.1
theorem controls :
    rejected [.put 0 1 2 1 (.created 0),cap] ∧ rejected [put,.cap 2 5] ∧
    rejected [put,.other,cap] ∧ rejected [.leave] ∧ rejected [put,.leave] ∧
    rejected [put,put,cap] ∧ rejected [put,.give] ∧
    rejected [.put 0 0 2 1 (.incoming 1),cap] := by
  repeat' first | apply And.intro | apply wrongTrace; decide +kernel

theorem badStates :
    resourceTransition p (frame (takeS.set 1 (.owner (some 3))) issued) (.move 2 1) = none ∧
    resourceTransition p (frame (takeS.set 8 (.loan .shared 2)) issued) (.move 2 1) = none ∧
    borrowHoldsReplacing p (frame (movedS.set 1 .empty) sealedH) = false ∧
    borrowHoldsReplacing p (frame (movedS.set 2 liveB) sealedH) = false ∧
    borrowHoldsReplacing p (frame (movedS.set 3 (.designates 42)) sealedH) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end CRust.ResourceCFG.Symbolic
