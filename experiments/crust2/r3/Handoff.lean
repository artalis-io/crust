import Paths
namespace Crust2.Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
-- Between calls the one transferred root is rebound as the next input.
-- Preserve the level field even though release does not read it.
def imported (fs : List (Nat × Nat × V)) : State := {s4_1 with fields := fs}

theorem handoff (z : Int) (t : State) (path : Runs p3 (inputCase true z) t)
    (success : t.ret = some (.root 0)) :
    t.extent = 16 ∧ exportOK t.extent 0 = true ∧
    accepts p4 (imported t.fields) q4_1 = true := by
  have move : exportOK 16 0 = true := by decide +kernel
  simp only [inputCase,Bool.not_true,Bool.false_eq_true,if_false] at path
  split at path
  · have h := (sound3_1.2.2 t path).2
    simp [q3_1,matchesOut,success] at h
    rw [h.2.1,h.2.2]
    exact ⟨rfl,move,by decide +kernel⟩
  split at path
  · have h := (sound3_3.2.2 t path).2
    simp [q3_3,matchesOut,success] at h
    rw [h.2.1,h.2.2]
    exact ⟨rfl,move,by decide +kernel⟩
  have h := (sound3_2.2.2 t path).2
  simp [q3_2,matchesOut,success] at h
  rw [h.2.1,h.2.2]
  exact ⟨rfl,move,by decide +kernel⟩

theorem consumeExport (z : Int) (t u : State) (path : Runs p3 (inputCase true z) t)
    (success : t.ret = some (.root 0)) (destroy : Runs p4 (imported t.fields) u) :
    retiredPost [2] u := by
  simpa [retiredPost,q4_1,matchesOut] using
    (allReturns (handoff z t path success).2.2).2.2 u destroy
end Crust2.Flow
