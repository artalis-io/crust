import Domain
namespace CRust.ResourceCFG.Symbolic
open First AllocationHistory L1
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- The exit descriptor exposes the existing primitive for a local
-- reduction only. An entry/exit hybrid cannot pass global admission.
def acquire : Term := .createValue 2 3 7 1 2 none
def direct : Term := .createValue 1 3 7 1 2 dest
def project (t : Term) : Program := {pg 16 with
  literals := [(8,576)]
  inputValues := [(1,11,10)]
  exitRecord := some {root:=0,inst:=3,key:=8,alignment:=8}
  blocks := [⟨[.allocatorRequire 3 3],t⟩,⟨[.move 2 1,capWrite],.edges [2]⟩,⟨[],.edges []⟩]}
def p := project acquire
def baseS (b : Binding) : Store :=
  [.bytes (some 3) 8 0,b,.empty,.empty,.range 0 maxSize,.range 0 maxSize,
   .empty,.empty,.empty,.facts [],.range 0 maxSize,.value 10]
def live : ExecutionPoint := ⟨0,0,baseS (.owner (some 3)),zeroH,[],0⟩
def absent : ExecutionPoint := ⟨0,0,baseS .null,emptyH,[],0⟩
theorem entries : entryStarts p = [live,absent] := by rfl
def narrowed (lo hi : Nat) : ExecutionPoint :=
  {absent with store := (((absent.store.set 4 (.range 0 0)).set 5 (.range 0 0)).set 6 (.range lo hi)).set 7 (.value 6)}
def before := narrowed 1 (maxSize/2)
def takeS := before.store.set 2 liveB
def issued := emptyH.fresh 2
def hold : ExecutionPoint := ⟨1,1,takeS,issued,[],0⟩
def denied : ExecutionPoint := ⟨2,1,before.store.set 2 .null,emptyH,[],0⟩
theorem fork : allNextPoints p before = some [hold,denied] := by rfl
theorem noPositive : allNextPoints p (narrowed 0 maxSize) = none := by rfl
theorem symbol : p.literals.lookup 6 = none ∧ localSymbol p before.store 7 = some 6 ∧
    positiveKey p before.store 6 = true ∧ p.allocatorAlignments.lookup 3 = some 8 ∧
    designated p before.store 3 = some 3 := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem missing : allNextPoints p {before with store := before.store.set 3 .null} = none := by rfl
theorem refused : entryComposes p = false ∧ exportComposes p = false := by decide +kernel

def movedS := (takeS.set 2 .empty).set 1 liveB
def movedH := issued.move 2 1
theorem moveOk : resourceTransition p (pointFrame hold) (.move 2 1) = some (movedS,movedH) := by rfl
theorem primitiveGap : movedH.installed 1 = none ∧ movedH.pending = none ∧
    (movedH.live 1).map LiveAllocation.evidence = some none := by exact ⟨rfl,rfl,rfl⟩
def bound := emptyH.fresh 1 none dest
theorem fusion : allNextPoints (project direct) before =
    some [⟨1,1,movedS,bound,[],0⟩,⟨2,1,before.store,emptyH,[],0⟩] := by rfl
theorem sameOwner (i : Nat) : movedH.live i = bound.live i := by
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
def doneH := relateExtent p movedS (storeHistory bound 0 2 (cells 6)) 0 0 2 6
theorem capacity : resourceTransition p (frame movedS bound) capWrite = some (movedS,doneH) := by rfl
theorem linked : doneH.installed 1 = some (.incoming 0,⟨0,0⟩,.created 0) ∧
    doneH.related 1 = some (.incoming 0,2) ∧ doneH.fieldEnv 0 = some (cells 6) ∧
    borrowChildCurrent p (frame movedS doneH) ent = true := by exact ⟨rfl,rfl,rfl,rfl⟩
end CRust.ResourceCFG.Symbolic
