import Conditions
import Witness
namespace Crust2.Link.Tests
open CRust.ResourceCFG
set_option maxRecDepth 8192

def region : Region := ⟨7,11,.created 0,4096,16,2,8⟩
def before : World := ⟨owned,allocated 16 0,fun j => if j = .created 0 then some region else none⟩
def after : World := ⟨empty,(allocated 16 0).retire 0,fun _ => none⟩
theorem acquiredOwner : owns before (addr 0) region := by
  refine ⟨⟨rfl,rfl,rfl,by decide,⟨_,rfl,rfl,rfl⟩⟩,rfl,?_⟩
  intro i a live _
  by_cases h : i = 0
  · exact h
  change (if i = 0 then some ⟨.created 0,none,some ⟨2,16,some 8⟩⟩ else none) = some a at live
  have ne : i ≠ 0 := h
  simp [ne] at live

theorem validRelease : releaseVC free (pool 16) before after (addr 0) region 2 16 [1] := by
  refine ⟨acquiredOwner,rfl,rfl,?_⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  exact ⟨rfl,rfl,rfl,rfl,by intro a ha; change none = some a at ha; cases ha⟩

theorem staleView : ¬ owns after (addr 0) region := by
  intro h
  have bad := h.2.1
  change false = true at bad
  cases bad

theorem invalidFrame : ¬ isolated before after 0 := by
  intro h
  have bad := h.1
  change some (Binding.bytes (some 2) 3 0) = some Binding.empty at bad
  cases bad

theorem branchSample : branchVC branch 1 18 ∧ branchVC branch 0 21 := by
  exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem promotedSample : Crust2.Link.compareVC lower ⟨i32,-3⟩ ⟨i32,1⟩ ⟨i32,1⟩ :=
  ⟨rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
theorem badPromotion : ¬ Crust2.Link.compareVC lower ⟨u64,0⟩ ⟨i32,1⟩ ⟨i32,1⟩ := by
  intro h
  have wrong : u64 = i32 := h.2.1
  cases wrong

def pos : Place := ⟨.automatic 3 1,0,4⟩
def cells (mode : CRust.Mode) (z : Option Datum) : Cells := fun p =>
  if p = pos then some ⟨z,mode,1⟩ else none
def number : Datum := .scalar ⟨i32,1⟩
def readExample : Access :=
  ⟨pos,cells .shared (some number),cells .shared (some number),3,4,1,4,number,number⟩
theorem sharedRead : accessVC before (addr 0) region readExample false := by
  refine ⟨by decide,by decide,by decide,rfl,?_,rfl,⟨_,rfl,rfl,?_⟩⟩
  · intro p c eq diff
    change cells .shared (some number) p = some c at eq
    change p ≠ pos at diff
    simp [cells,diff] at eq
  · exact ⟨rfl,rfl⟩
theorem denyWrite : ¬ accessVC before (addr 0) region readExample true := by
  intro ok
  obtain ⟨c,h,ex⟩ := (writeExclusive ok).1
  change some (Cell.mk (some number) .shared 1) = some c at h
  cases h
  cases ex
theorem noInitializedValue : ¬ accessVC before (addr 0) region
    {readExample with before := cells .shared none} false := by
  intro ok
  obtain ⟨c,h,init⟩ := readInitialized ok
  change some (Cell.mk none .shared 1) = some c at h
  cases h
  cases init

theorem wrongDesignation : ¬ pointerVC before
    {readExample with input := .address (addr 0),output := .address (addr 1)} region := by
  intro h
  have ne : (addr 0).lifetime = (addr 1).lifetime := pointerKeepsLifetime h rfl rfl
  cases ne

theorem unknownSelected : select foreign = .blocked := by decide +kernel
theorem wrongSlot : (transfer (pool 16) owned (allocated 16 0) (addr 0) 0).isNone = true := by rfl
end Crust2.Link.Tests
