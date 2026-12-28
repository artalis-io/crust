import Packets
namespace Crust2.Flow
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

theorem entry7 : ∃ t, Runs p7 s7_0 t := sound7_0.2.1
theorem output7 (t : State) (run : Runs p7 s7_0 t) :
    balanced t = true ∧ t.events = [2] ∧ t.ret = some .void ∧
    t.extent = 0 ∧ t.fields = [] := by
  simpa [q7_0,matchesOut] using sound7_0.2.2 t run

theorem isolation7 {α : Type} (before after : α) (t : State)
    (run : Framed p7 s7_0 before t after) : before = after :=
  (frameAndPost (Bool.and_eq_true_iff.mp check7_0).2 run).1

theorem noDescriptor7 : accepts p7 {s7_0 with fields := []} q7_0 = false := by decide +kernel
theorem wrongInstance7 : accepts p7 {s7_0 with fields := [(48,8,.nil)]} q7_0 = false := by decide +kernel
theorem wrongSize7 : accepts p7 {s7_0 with extent := 41303} q7_0 = false := by decide +kernel
theorem stale7 : accepts p7 {s7_0 with gen := 1} q7_0 = false := by decide +kernel
theorem absentRelease7 : accepts (p7.filter (·.id != 14)) s7_0 q7_0 = false := by decide +kernel
theorem falseOutcome7 : accepts p7 s7_0 [⟨[],.void,0,[]⟩] = false := by decide +kernel
theorem wrongLayout7 : accepts p7 {s7_0 with fields := [(56,8,.instanceRef)]} q7_0 = false := by decide +kernel
theorem wrongProvider7 : accepts (p7.map fun i =>
    if i.id == 14 then ⟨14,.dropBytes 0⟩ else i) s7_0 q7_0 = false := by decide +kernel
end Crust2.Flow
