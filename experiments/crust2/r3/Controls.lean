import Paths
import Packets
import Witness
namespace Crust2.Flow
open Crust2.Link CRust.ResourceCFG
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem absentGoals : exactRows (rows2.map fun r => {r with labels := []}) p2 [23,24,25,26] = false :=
  by decide +kernel

theorem uncoveredRead : exactRows rows2 (p2.filter (·.id != 10)) [23,24,25,26] = false :=
  by decide +kernel

theorem incorrectSize : accepts (p4.map fun i =>
    if i.id == 23 then ⟨23,.val (.bytes 8)⟩ else i) s4_1 q4_1 = false := by decide +kernel
theorem uninitialized : accepts p4 {s4_1 with fields := []} q4_1 = false := by decide +kernel
theorem missingInstance : accepts p4 {s4_1 with fields := [(8,8,.nil)]} q4_1 = false := by decide +kernel
theorem missingWrite : accepts (p3.filter (·.id != 57)) s3_1 q3_1 = false := by decide +kernel
theorem falseReturn : accepts p3 s3_0 [⟨[],.root 0,16,[]⟩] = false := by decide +kernel
theorem noUnjustifiedSplit : accepts p3 {s3_2 with band := ⟨0,9⟩} q3_2 = false := by decide +kernel
theorem mixedGuard : uniform ⟨0,9⟩ true 1 = none := by decide +kernel

def freed : State := {s4_1 with gen := 1, extent := 0, fields := [], events := [2]}
theorem secondRelease : step ⟨13,.dropBytes 9591⟩
    {freed with stack := [.bytes 16,.root 0,.instanceRef,.provider 9591]} = none := by rfl
theorem replacement :
    let a := {freed with stack := [.bytes 16,.instanceRef,.provider 7802]}
    let choice := step ⟨32,.obtainBytes 7802⟩ a
    choice.any (fun next => next.any fun t => live t 1 && !live t 0 && t.fields.isEmpty) = true :=
  by decide +kernel

theorem wrongFrame {p s t q} (ok : vc q p s = true) :
    ¬ Framed p s (0:Nat) t 1 := fun path => Nat.zero_ne_one (frameAndPost ok path).1

-- Reuse actual R2 allocation fork and historical provenance extraction.
theorem installedFork (n g id : Nat) (positive : 0 < n) (bounded : n < 2^64) :
    forkVC (api id "acquire") n g :=
  bothOutcomes _ _ _ rfl rfl positive bounded

theorem capturedRelease {id n g} (ok : dropOK id n g = true) :
    ∃ store history, release (api id "release") (pool n) owned (allocated n g)
       ⟨0,.created g,0,0⟩ 2 n = some (store,history) ∧ history.live 0 = none ∧
       ((allocated n g).live 0).bind LiveAllocation.evidence = some ⟨2,n,some 8⟩ := by
  unfold dropOK at ok
  cases h : release (api id "release") (pool n) owned (allocated n g)
      ⟨0,.created g,0,0⟩ 2 n with
  | none => simp [h] at ok
  | some pair =>
    rcases pair with ⟨store,history⟩
    simp [h] at ok
    exact ⟨_,_,rfl,ok.2,rfl⟩
end Crust2.Flow
