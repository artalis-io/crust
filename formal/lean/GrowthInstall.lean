import Boundary

namespace CRust.ResourceCFG.GrowthInstall
open First Symbolic L1
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The additional input survives in symbol 10. Only after evaluating
-- the growth guards can its local 11 be reused for the captured old size.
def replace : Term := .resizeChild 1 2 3 11 7 1 2
def liveProgram : Program := {loan with
  entryRecord := some {ent with prefixPreserved := true}
  blocks := [⟨[],replace⟩,⟨[.move 2 1,capWrite],.edges [2]⟩,⟨[],.edges []⟩]}
def lenBound := rowSub (rowUnit liveProgram 4) (rowUnit liveProgram 6)
def current : ExecutionPoint := {live with store :=
  ((((live.store.set 6 (.range 1 (maxSize/2))).set 7 (.value 6)).set 11 (.value 5)).set 9 (.facts [lenBound]))}

theorem reachableFact {l a k m d : Nat} {env : Nat → Int}
    (init : l ≤ k) (width : k ≤ maxSize) (h : Symbolic.Reach l a k m d)
    (len : env 4 = l) (size : env 6 = d) :
    0 < d ∧ d ≤ maxSize/2 ∧ GraphArithmetic.Holds [lenBound] env := by
  obtain ⟨_,_,amount,more,hi,_⟩ := connects (Nat.le_trans init width) ((reachIff ..).mp h)
  refine ⟨by omega,hi,?_⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  subst r
  unfold lenBound
  rw [value_rowSub env (by rfl),value_rowUnit env (by decide),value_rowUnit env (by decide)]
  omega

def liveFork := allNextPoints liveProgram current
def replacement : Option BlockValues := do
  let [yes,_] ← liveFork | none
  evaluateEffects liveProgram yes [.move 2 1,capWrite]

def startsOK : Bool := entryComposes skeleton && exportComposes skeleton &&
  !(exportOK live) && !(exportOK (liveAt 0 0)) && exportOK (liveAt 1 maxSize)

def checkFirst : Bool := Id.run do
  let some [yes,no] := allNextPoints p before | return false
  let some [placed,miss] := allNextPoints (project direct) before | return false
  let some (moved,h) := resourceTransition p (pointFrame yes) (.move 2 1) | return false
  let some (written,h') := resourceTransition p (pointFrame placed) capWrite | return false
  if moved != placed.store || written != moved || h.next != placed.history.next then return false
  let ticket := AllocationName.created 0
  let ids := fun (hist : AllocationHistory) (i : Nat) => (hist.live i).map LiveAllocation.identity
  if !(List.range p.slots.length).all (fun i => ids h i == ids placed.history i) then return false
  if h'.prefixBounds ticket != none || written[4]? != some (.range 0 0) then return false
  let seeded := h'.withPrefix fun id => if id = ticket then some [4] else h'.prefixBounds id
  return yes.pc == 1 && no.pc == 2 && placed.pc == 1 && miss.pc == 2 &&
    yes.store[1]? == some .null && yes.store[2]? == some liveB &&
    ids yes.history 2 == some ticket && yes.history.next == 1 &&
    !borrowHoldsReplacing p (pointFrame yes) &&
    no.store == before.store.set 2 .null && miss.store == before.store &&
    written[1]? == some liveB && written[2]? == some .empty &&
    localSymbol p written 7 == some 6 && p.allocatorAlignments.lookup 3 == some 8 &&
    borrowHoldsReplacing p (frame written seeded) &&
    borrowedExit liveProgram (frame written seeded) && borrowedExit liveProgram (pointFrame no)

def checkLive : Bool := Id.run do
  let some [yes,no] := liveFork | return false
  let some out := replacement | return false
  return yes.pc == 1 && no.pc == 2 &&
    yes.history.pending == some ⟨.incoming 0,1,.incoming 1,.created 0,3⟩ &&
    yes.store[2]? == some liveB && (yes.history.live 1).isNone &&
    out.history.pending.isNone && out.store[1]? == some liveB && out.store[2]? == some .empty &&
    out.history.installed 1 == some (.incoming 0,⟨0,0⟩,.created 0) &&
    out.history.related 1 == some (.incoming 0,2) && out.history.prefixBounds (.created 0) == some [4,6] &&
    no.store == current.store.set 2 .null && borrowedExit liveProgram out &&
    borrowedExit liveProgram (pointFrame no)

-- An exact window admits no intervening events. Both successors of
-- allocation and both exits without allocation must pass the loan check.
def installation (trace : List Event) : Bool :=
  trace == [put,cap] && startsOK && checkFirst && checkLive &&
  borrowedExit liveProgram (pointFrame live) && borrowedExit liveProgram (pointFrame nullAt)

theorem sequence {t} (ok : installation t = true) :
    Completes hold t finished ∧ sole issued 2 ∧ sole movedH 1 ∧ sole finished.history 1 := by
  simp only [installation,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1.1.1.1.1]
  exact ⟨complete,linear.1,linear.2.1,linear.2.2.2⟩

theorem liveFrame : entryStarts liveProgram = [live,absent] ∧
    resizeChildAdmitted liveProgram (pointFrame current) 1 11 = true ∧
    current.history.installed 1 = some (.incoming 0,⟨0,0⟩,.incoming 1) ∧
    current.history.related 1 = some (.incoming 0,2) ∧
    localSymbol liveProgram current.store 11 = some 5 ∧
    localSymbol liveProgram current.store 7 = some 6 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem checkEntry : startsOK = true := by decide +kernel
theorem checkAcquisition : checkFirst = true := by unfold checkFirst; closeFirst
theorem checkReplacement : checkLive = true := by unfold checkLive replacement liveFork; unfold allNextPoints frameSuccessors frameTargets successors resizeChildStores; closeFirst
theorem witness : installation [put,cap] = true := by
  rw [installation,checkEntry,checkAcquisition,checkReplacement]
  closeFirst
end CRust.ResourceCFG.GrowthInstall
