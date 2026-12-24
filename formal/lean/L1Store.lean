import Closure

namespace CRust.ResourceCFG.L1Store
open L1 L1a
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

-- Canonical stores at the only boundary. No loan, view, temporary
-- owner, or unlisted fact can survive this equality.
def shape (back : Bool) : Store :=
  let word := Binding.range 0 maxSize
  [.bytes (some 3) 18 0, if back then .bytes (some 3) 17 0 else .owner (some 3),
   .empty,.empty,word,word,.value 5,if back then .value 17 else .empty,
   word,.value 8,.empty,.value 4,
   .facts (if back then [r0,r1,r2,r13,r14,r15,r16,r21,r22,r23] else [r0,r1,r2,r13]),
   .value 14,word,if back then .value 16 else .empty,
   if back then word else .empty,if back then word else .empty,.empty]

def clean (h : AllocationHistory) (i : Nat) :=
  (h.live i).isNone && (h.installed i).isNone && (h.related i).isNone

def exactPoint (back : Bool) (x : ExecutionPoint) : Bool :=
  let h := x.history
  let g := if back then 1 else 0
  let k := if back then 17 else 5
  let child := ticket g
  x.pc == 1 && x.visit == (if back then 5 else 1) &&
  x.invocation == 0 && x.definitions.isEmpty && decide (x.store = shape back) &&
  h.next == g && h.contentEpoch == g && h.pending.isNone &&
  (List.range 17).all (fun i => clean h (i+2)) &&
  (h.installed 0).isNone && (h.related 0).isNone &&
  decide (h.installed 1 = some (.incoming 0,⟨0,0⟩,child)) &&
  decide (h.related 1 = some (.incoming 0,2)) &&
  decide (h.prefixBounds child = some (if back then [4,17] else [4])) &&
  ((h.live 1).any fun c => c.identity == child && c.evidence.isNone && c.object.isNone) &&
  ((h.live 0).any fun root =>
    root.identity == .incoming 0 && decide (root.evidence = some ⟨3,32,some 8⟩) &&
    root.fields.any fun f => decide (f.cells =
      [none,some (.symbol 4),some (.symbol k),some (.descriptor 3)]))

-- No mutable store parameter. Re-entry takes place only after complete
-- discharge and validation of both independently computed points.
def ready := cut.any (exactPoint false) && successful.any (exactPoint true)

theorem head_exact : cut.any (exactPoint false) = true := by kernel_segment
theorem back_exact : successful.any (exactPoint true) = true := by kernel_segment
theorem checked : ready = true := by rw [ready,head_exact,back_exact]; rfl
end CRust.ResourceCFG.L1Store
