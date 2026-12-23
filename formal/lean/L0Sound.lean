import L0Cut
namespace CRust.ResourceCFG.Cut
open L0Loop GraphArithmetic
set_option maxHeartbeats 3000000

theorem restore {p : Plan} {s e z rs} (shape : Shape p)
    (test : Checked p s rs (put e p.scratch z) ((obligations p).map (liftRow p))) :
    Active p (put e p.column z) := by
  have all : Holds (obligations p) (put e p.column z) := by
    intro r hr
    rw [← shape.transfer r hr e z]
    exact checked_sound test _ (List.mem_map_of_mem hr)
  exact ⟨fun _ m => all _ (List.mem_append_left _ m),
         fun _ m => all _ (List.mem_append_right _ m)⟩

inductive Walk (p : Program) : ExecutionPoint → ExecutionPoint → Prop where
  | stay : Walk p a a
  | hop : L0Link.edge p a b → Walk p b c → Walk p a c

theorem covers {p h i e b q a u}
    (proof : Cert p h i e b q a) (run : Segment p e b q u) :
    ∃ t, Walk p.graph a t ∧ ∃ flag, Cert p h i e flag u t ∧
      (flag = true → b = true ∧ u.visit = q.visit) := by
  induction run generalizing a with
  | stop => exact ⟨_,.stay,_,proof,fun h => ⟨h,rfl⟩⟩
  | @step b q t u noncut step _ ih =>
    obtain ⟨xs,exec,mem⟩ := step
    cases proof with
    | restart same => exact absurd same (noncut.resolve_left (by decide))
    | finish _ _ _ dead => rw [dead] at exec; contradiction
    | node choose _ _ _ matchC _ matchS member next =>
      rw [exec] at matchC
      cases matchC
      obtain ⟨last,steps,flag,cert,impossible⟩ := ih (next _ mem)
      exact ⟨_,.hop ⟨_,matchS,member _ mem⟩ steps,flag,cert,
        fun h => False.elim (Bool.false_ne_true (impossible h).1)⟩

structure Admitted (p : Plan) : Prop where
  shape : Shape p
  establish : ∀ r ∈ p.invariant, pathEntails (pathContext p.graph p.head p.frame) r = true
  segments : ∀ h i v e, Active p e →
    Cert p h i e true (point p h i v) (point p h i v)

def Guarantees (p : Plan) (h : AllocationHistory) (i : Nat) (e : Env)
    (f : BlockValues) (r : ReturnEvidence) : Prop :=
  f.history = h ∧ f.invocation = i ∧ f.store = p.head ∧
  ∃ final : Env, AgreeOff [p.column] e final ∧ Active p final ∧
    r.value = ⟨p.ty,final p.column⟩ ∧ Holds (p.goals f.pc) final ∧
    ∃ a sf, ∃ sr : ReturnEvidence,
      evaluateOutcomeAt .scalar p.graph a [⟨p.ty,final p.column⟩] = some (sf,sr) ∧
      sf.history = h ∧ sf.invocation = i ∧ sf.pc = f.pc ∧ sr.value = r.value

/-- All n back edges have real symbolic paths, a checked result, a slot
    projection and a new head satisfying establishment and the frame. -/
inductive Matched (p : Plan) (h : AllocationHistory) (i : Nat) :
    Nat → Nat → Env → BlockValues → ReturnEvidence → Prop where
  | last : Walk p.graph (point p h i v) a →
      a.store[p.localSlot]? = some (.value p.column) → r.value = ⟨p.ty,e p.column⟩ →
      evaluateOutcomeAt .scalar p.graph a [⟨p.ty,e p.column⟩] = some (sf,sr) →
      sf.pc = f.pc → sr.value = r.value →
      Matched p h i v 0 e f r
  | next : Walk p.graph (point p h i v) a → a.pc = p.pc → a.history = h →
      Segment p e true (point p h i v) q → q.pc = p.pc → q.store = p.head → q.history = h →
      q.invocation = i →
      a.invocation = i → a.definitions = [] → Rebind p a.store rs →
      Result p q z → q.visit = a.visit → Active p (put e p.column z) →
      Matched p h i a.visit n (put e p.column z) f r → Matched p h i v (n+1) e f r

theorem cut_sound {p : Plan} {h i v n e f r} (gate : Admitted p)
    (input : Holds (pathContext p.graph p.head p.frame) e)
    (run : Runs p h i v n e f r) :
    Matched p h i v n e f r ∧ Guarantees p h i e f r := by
  induction run with
  | @last e v q f r path returned =>
    have active : Active p e := ⟨input,fun _ m => pathEntails_sound (gate.establish _ m) input⟩
    obtain ⟨a,walk,flag,leaf,_⟩ := covers (gate.segments h i v e active) path
    cases leaf with
    | node _ _ _ dead => rw [dead] at returned; contradiction
    | restart _ _ _ _ _ _ _ _ _ dead => rw [dead] at returned; contradiction
    | finish _ _ _ _ _ ret hist inv st localAt val back _ sh si sp sv test =>
      rw [returned] at ret
      cases ret
      exact ⟨.last walk localAt val back sp sv,hist,inv,st,e,fun _ _ => rfl,active,val,
        checked_sound test,_,_,_,back,sh,si,sp,sv⟩
  | @more e v q z n f r path atCut progress value _ ih =>
    have active : Active p e := ⟨input,fun _ m => pathEntails_sound (gate.establish _ m) input⟩
    obtain ⟨a,walk,flag,leaf,noEntry⟩ := covers (gate.segments h i v e active) path
    cases leaf with
    | node _ whereAt =>
      have bad := whereAt.resolve_right (fun ne => ne atCut)
      exact absurd (noEntry bad).2 (Nat.ne_of_gt progress)
    | finish away => exact absurd atCut away
    | @restart _ _ w rs qc pc visit qh hist qi inv qs defs _ got bind test =>
      have eq := result_unique value got
      subst w
      have valid := restore gate.shape test
      obtain ⟨matched,fh,fi,fs,endEnv,off,rest⟩ := ih valid.1
      refine ⟨.next walk pc hist path qc qs qh qi inv defs bind value visit valid (visit ▸ matched),fh,fi,fs,endEnv,?_,rest⟩
      intro j hj
      rw [off j hj,put,if_neg (show j ≠ p.column from fun eq => hj (by simp [eq]))]

end CRust.ResourceCFG.Cut
