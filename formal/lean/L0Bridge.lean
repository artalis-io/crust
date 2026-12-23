import L0Grow
namespace CRust.ResourceCFG.Cut
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000

/-- Interpret the actual extent binding in the current valuation. -/
def Read (p : Plan) (s : Store) (e : Env) (x : CInt.Val) :=
  ∃ k, localSymbol p.graph s p.localSlot = some k ∧ x = ⟨p.ty,e k⟩

theorem readAt {p s k e x} (shape : Shape p)
    (slot : s[p.localSlot]? = some (Binding.value k)) (val : x = CInt.Val.mk p.ty (e k)) :
    Read p s e x := by
  refine ⟨k,?_,val⟩
  simp [localSymbol,shape.types.1,slot]

theorem deterministic {p s e x y} (a : Read p s e x) (b : Read p s e y) : x = y := by
  obtain ⟨k,h,rfl⟩ := a
  obtain ⟨j,g,rfl⟩ := b
  rw [h] at g
  cases g
  rfl

/-- The parameter used by evaluateOutcomeAt is recovered from the current
    local. Each back edge connects a real concrete instruction to the same
    value on both sides of the symbolic projection. -/
inductive Linked (p : Plan) (h : AllocationHistory) (i : Nat) :
    Nat → Nat → Env → BlockValues → ReturnEvidence → Prop where
  | finish : Walk p.graph (point p h i v) a →
      Read p a.store e r.value →
      evaluateOutcomeAt .scalar p.graph a [r.value] = some (sf,sr) →
      sf.pc = f.pc → sr.value = r.value → Linked p h i v 0 e f r
  | repeatStep : Segment p e true (point p h i v) q → q.pc = p.pc →
      q.history = h → q.invocation = i → q.store = p.head →
      Walk p.graph (point p h i v) a → a.pc = p.pc → a.history = h → a.invocation = i →
      a.visit = q.visit → a.definitions = [] → Rebind p a.store rs → Result p q z →
      Read p a.store (put e p.scratch z) ⟨p.ty,z⟩ →
      Read p p.head (put e p.column z) ⟨p.ty,z⟩ →
      Active p (put e p.column z) →
      Linked p h i q.visit n (put e p.column z) f r → Linked p h i v (n+1) e f r

theorem bind {p h i v n e f r} (shape : Shape p) (m : Matched p h i v n e f r) :
    Linked p h i v n e f r := by
  induction m with
  | last walk slot val ret pc same =>
    rw [← val] at ret
    exact .finish walk (readAt shape slot val) ret pc same
  | next walk pc ah segment qc qs qh qi ai defs rebind result visits active _ ih =>
    refine .repeatStep segment qc qh qi qs walk pc ah ai visits.symm defs rebind result
      (readAt shape rebind.1 ?_) (readAt shape shape.carried ?_) active (visits ▸ ih)
    all_goals simp [put]

theorem linkage {p h i v n e f r} (gate : Admitted p)
    (input : Holds (pathContext p.graph p.head p.frame) e)
    (run : Runs p h i v n e f r) :
    Linked p h i v n e f r ∧ Guarantees p h i e f r :=
  ⟨bind gate.shape (cut_sound gate input run).1,(cut_sound gate input run).2⟩

theorem closed {n e b u} (ok : L0Link.Valid e) (path : Finite Double.loop n e b u)
    (h i v) :
    ∃ f r, Runs Grow.grow h i v n e f r ∧ Linked Grow.grow h i v n e f r ∧
      Guarantees Grow.grow h i e f r ∧ r.value.z = u 0 ∧ e 1 ≤ r.value.z := by
  obtain ⟨f,r,run,eq⟩ := Grow.realize ok path h i v
  obtain ⟨matched,post,ge⟩ := Grow.linked ok run
  exact ⟨f,r,run,bind Grow.shape matched,post,eq,ge⟩
end CRust.ResourceCFG.Cut
