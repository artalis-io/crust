import Components
import Growth

namespace CRust.ResourceCFG.First
open AllocationHistory
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- Proof projection only. Four dense indices represent the selected offsets
-- msg_buf, msg_len, msg_cap, alloc. No synthetic child at entry.
def recLayout : IntegerRecordLayout :=
  ⟨0,576,8,64,[⟨216,8,.owned⟩,⟨224,8,.int Components.word⟩,
              ⟨232,8,.int Components.word⟩,⟨456,8,.descriptor⟩]⟩
def ent : EntryRecord := {
  root := 0, inst := 3, key := 8, alignment := 8, descriptor := some (3,3)
  child := some ⟨1,2,true⟩, scalars := [(1,4),(2,5)]
  relations := [.le 1 2], exitRelations := [.le 1 2], initialized := some 1 }
def dest : Option (Slot × OwnedProjection) := some (0,⟨0,0⟩)
def create : Term := .createSized 1 3 6 1 2 dest
def capWrite := Effect.storeValue 0 0 2 7
-- A family indexed by the concrete evaluated size, NOT a static CFG
-- encoding a dynamic request. Slot 10 is the next requested extent.
def pg (n : Nat) : Program := {
  slots := [.owner,.owner,.owner,.allocator,.symbol,.symbol,.symbol,.extent,.symbol,.facts,.symbol,.extent]
  shape := some ⟨0,some 3,[1]⟩, blocks := [⟨[],create⟩]
  intent := .drop, sizeBits := some 64, ownedProjections := [(⟨0,0⟩,1)]
  ownedExtents := [(1,0,2)], integerRecord := some recLayout
  allocatorInstances := [3], allocatorAlignments := [(3,8)]
  literals := [(6,n),(8,576),(10,32)]
  entryRecord := some ent, borrowShape := true, receiver := some .exclusive
  factsSlot := some 9 }
def st (b : Binding) : Store :=
  [.bytes (some 3) 8 0,b,.empty,.empty,.range 0 0,.range 0 0,.empty,.value 6,
   .empty,.facts [],.empty,.value 10]
def emptyH : AllocationHistory :=
  ⟨0,0,fun j => if j = 0 then some (entryRoot ent recLayout) else none,
   fun _ => none,fun _ => none,none,fun _ => none⟩
def frame (s : Store) (h : AllocationHistory) : BlockValues := ⟨s,h,[],0,0,0,0⟩
def liveB : Binding := .bytes (some 3) 6 0
def newH (n : Nat) := emptyH.afterEdge (pg n) 0 create
def ready (n : Nat) := frame (st liveB) (newH n)
def stored (n : Nat) := resourceTransition (pg n) (ready n) capWrite

theorem layoutOK : recLayout.valid = true := by decide +kernel
theorem empty : (st .null)[1]? = some .null ∧ emptyH.live 1 = none ∧
    emptyH.installed 1 = none ∧ emptyH.related 1 = none ∧ emptyH.pending = none ∧
    designated (pg 1) (st .null) 3 = some 3 ∧ permitted (st .null) 0 false = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem firstBranches (n : Nat) (pos : 0 < n) :
    frameTargets (pg n) (frame (st .null) emptyH) create =
      some [⟨1,st liveB⟩,⟨2,st .null⟩] := by
  have ok : ((pg n).literals.lookup 6).any (· > 0) = true := by
    change decide (n > 0) = true
    exact decide_eq_true pos
  simp only [create,frameTargets,successors,ok]
  rfl

theorem occupied (n : Nat) : frameTargets (pg n) (ready n) create = none := by
  rfl
theorem failed (n : Nat) : emptyH.afterEdge (pg n) 1 create = emptyH := rfl
theorem created (n : Nat) : (newH n).live 1 =
    some ⟨.created 0,none,some ⟨3,n,some 8⟩⟩ ∧
    (newH n).installed 1 = some (.incoming 0,⟨0,0⟩,.created 0) ∧
    (newH n).related 1 = none ∧ (newH n).next = 1 ∧
    (newH n).pending = none := by exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def cells (k : Nat) : ScalarRecord :=
  ⟨0,[none,some (.symbol 4),some (.symbol k),some (.descriptor 3)]⟩
def post (n : Nat) : AllocationHistory :=
  relateExtent (pg n) (st liveB) (storeHistory (newH n) 0 2 (cells 6)) 0 0 2 6

theorem writes (n : Nat) : stored n = some (st liveB,post n) := by rfl

theorem current (n : Nat) : (post n).fieldEnv 0 = some (cells 6) ∧
    (post n).related 1 = some (.incoming 0,2) ∧
    (post n).installed 1 = some (.incoming 0,⟨0,0⟩,.created 0) ∧
    (post n).live 1 = some ⟨.created 0,none,some ⟨3,n,some 8⟩⟩ ∧
    borrowChildCurrent (pg n) (frame (st liveB) (post n)) ent = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem notAdmitted : entryComposes (pg 16) = false ∧ exportComposes (pg 16) = false := by decide +kernel
end CRust.ResourceCFG.First
