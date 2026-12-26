import Link
namespace CRust.ResourceCFG.Symbolic
open First AllocationHistory L1
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

-- Isolate the admission barriers from the unchanged entry construction.
def skeleton : Program := {loan with allocatorAlignments := [], ownedExtents := [], blocks := [⟨[],.edges []⟩]}
theorem admittedEntry :
    entryComposes skeleton = true ∧ exportComposes skeleton = true ∧
    entryStarts skeleton = entryStarts p := by exact ⟨rfl,rfl,rfl⟩
theorem barriers :
    entryComposes {skeleton with allocatorAlignments := [(3,8)]} = false ∧
    entryComposes {skeleton with blocks := [⟨[.move 2 1],.edges []⟩]} = false ∧
    exportComposes {skeleton with ownedExtents := [(1,0,2)]} = false ∧
    exportComposes {skeleton with blocks := [⟨[],acquire⟩]} = false ∧
    allNextPoints loan before = none := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- The raw move followed by the raw store has no pending predecessor.
-- Without fusion it fails to bind the new installed member.
def rawH := relateExtent p movedS (storeHistory movedH 0 2 (cells 6)) 0 0 2 6
theorem rawGap :
    evaluateEffects p hold [.move 2 1,capWrite] = some ⟨movedS,rawH,[],3,1,1,0⟩ ∧
    rawH.related 1 = none ∧ rawH.installed 1 = none ∧
    borrowChildCurrent p (frame movedS rawH) ent = false := by exact ⟨rfl,rfl,rfl,rfl⟩

-- The success and refusal arms without extra authority.
theorem projectedCases :
    allNextPoints (project direct) {before with store := before.store.set 1 (.owner (some 3))} = none ∧
    allNextPoints (project direct) {before with store := before.store.set 8 (.loan .shared 0)} = none ∧
    allNextPoints (project (.createValue 1 3 7 1 2 (some (0,⟨0,1⟩)))) before = none ∧
    resourceTransition p (frame movedS bound) (.storeValue 0 0 2 11) =
      some (movedS,relateExtent p movedS (storeHistory bound 0 2 (cells 10)) 0 0 2 10) ∧
    (relateExtent p movedS (storeHistory bound 0 2 (cells 10)) 0 0 2 10).related 1 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem positiveLiveCoverage :
    First.installed First.first = true ∧ First.preserved First.first = true ∧
    located First.first.history 4096 = some (4096,.created 0) ∧
    located second.history 4096 = some (4096,.created 1) ∧ second.history.Retired (.created 0) :=
  ⟨afterFirst,afterFailure,reuse.2⟩
theorem missingR5Example : transfer 1 2 [7] [7,9] ∧ ¬ contentOK false 1 2 [7] [7,9] :=
  ⟨goodCopy.1,needsR5 1 2 [7] [7,9]⟩
theorem frameChange : ¬ W2 w2 (exampleCtx 16) 9 16 finished
    (pointFrame denied) ⟨Components.word,16⟩ := by
  intro h
  have eq := congrArg (fun f : BlockValues => f.store[1]?) (applicationSound h).2.2.2.1
  change some Binding.null = some liveB at eq
  cases eq
theorem queryFirst :
    W2 w2 (exampleCtx 16) 9 16 (pointFrame nullAt) (pointFrame nullAt) ⟨Components.word,16⟩ ∧
    Reach 0 1 0 16 16 ∧ Completes hold [put,cap] finished ∧
    Binds (fun i => if i = 6 then 16 else if i = 10 then 1 else 0) 1 16 16 ∧
    allNextPoints fragment (atPC before 0 2) = some [atPC hold 1 3,atPC denied 2 3] := by
  have app := readerApplies (c:=exampleCtx 16) (o:=9) (x:=16) rfl configured.caller (pointFrame nullAt)
  have both := coupled (a:=1) (d:=16) app zeroPlan.1
  have link := covers zeroPlan.1 (fun i => if i = 10 then 1 else 0) rfl rfl rfl
  exact ⟨app,both.2.2.1,complete,link.1,concreteEdges.2.2⟩
end CRust.ResourceCFG.Symbolic
