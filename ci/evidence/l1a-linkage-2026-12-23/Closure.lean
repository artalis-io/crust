import Witness
namespace CRust.ResourceCFG.L1a
open L1

-- A read at a generation returns none if the source is no longer live
-- or readable. The environment keeps the initialized loan stable.
structure SourceLoan (e : State) (n base : Nat) (read : Nat → Option Bytes)
    (src : Bytes) : Prop where
  initialized : e.frame.readable ≤ src.length
  bound : src.take e.frame.src.length = e.frame.src
  isolated : e.frame.srcBase + e.frame.src.length ≤ base ∨ base + 32 ≤ e.frame.srcBase
  stable : ∀ i ≤ n, read i = some src

theorem physical_run {p alloc e n t base read src} (law : PhysicalR5 alloc)
    (ds : DisjointResults alloc) (v : L1.Valid e) (entryGen : e.gen = 0)
    (sep : Apart e) (loan : SourceLoan e n base read src) (run : Run p alloc e n 0 t) :
    ∃ s, Linked e s n ∧ t = finish s ∧ Apart s ∧ read n = some src ∧
      ∀ dst : Bytes, dst.length = s.cap → dst.take s.len = s.content →
      let out := splice dst (src.take e.frame.src.length) e.len
      out.take e.len = e.content ∧
      (out.drop e.len).take e.frame.src.length = src.take e.frame.src.length ∧
      out.take e.need = e.content ++ e.frame.src ∧ out.length = s.cap ∧
      out.drop e.need = dst.drop e.need ∧ Post e n 0 t := by
  obtain ⟨_,s,visits,done⟩ := run
  have path := visits_reach visits
  obtain ⟨h,apart⟩ := finite_heads (project_r5 law) ds v entryGen sep path
  cases done with
  | copied _ room _ =>
    refine ⟨_,link path h,rfl,apart,loan.stable n (Nat.le_refl n),?_⟩
    intro dst extent old
    apply physical_exit law ds v entryGen sep path (enough room).2
    exact ⟨extent,old,by rw [h.stable]; exact loan.initialized,
      by rw [h.stable]; exact loan.bound⟩

theorem live_example : SourceLoan s0 2 16 (fun _ => some [10,11,12]) [10,11,12] ∧
    Run packet sameAddress s0 2 0 (finish s2) :=
  ⟨⟨by decide,rfl,Or.inl (by decide),fun _ _ => rfl⟩,many_run.1⟩

theorem expired {base read src} (dead : read 2 = (none : Option Bytes)) :
    ¬ SourceLoan s0 2 base read src := by
  intro loan
  have := loan.stable 2 (Nat.le_refl 2)
  rw [dead] at this
  contradiction

theorem misplaced : accept {packet with toPC := 2} = false := by
  simp only [accept,Bool.and_eq_false_iff,decide_eq_false_iff_not]
  left
  intro h
  exact (by decide : (2 : Nat) ≠ 1) (congrArg Packet.toPC h)

-- Both the observed back point and the reopened head must name the
-- same replacement. An arbitrary prior trace supplies its generation.
def Represents (q : Option ExecutionPoint) (n : Nat) (s : State) :=
  ∃ x, q = some x ∧ x.pc = 1 ∧
    (x.history.live 1).map (fun c => role n c.identity) = some s.child

theorem entry_link {alloc : Success} {e : State} (v : L1.Valid e)
    (g : e.gen = 0) (fits : e.need ≤ maxSize) :
    Linked e e 0 ∧ Represents cut 0 e ∧ Seen e [1] ∧ Visits alloc e 0 e := by
  have inv := establish v g
  obtain ⟨x,eq,pc,live,_⟩ := head_role inv
  exact ⟨link (alloc:=alloc) .start inv,⟨x,eq,pc,live⟩,⟨_,path1,holds1 v fits⟩,.initial⟩

theorem reopen {p alloc e n s t} (ok : accept p = true)
    (law : PhysicalR5 alloc) (ds : DisjointResults alloc)
    (v : L1.Valid e) (g : e.gen = 0) (sep : Apart e)
    (prior : Visits alloc e n s) (step : Step alloc s t) :
    p.fromPC = 4 ∧ p.toPC = 1 ∧ Represents cut n s ∧ Represents successful n t ∧
    Represents cut (n+1) t ∧ Carry s t ∧ Linked e t (n+1) ∧ Visits alloc e (n+1) t ∧
    s.child ∈ past (n+1) ∧ t.child ∉ past (n+1) ∧ t.frame = e.frame ∧
    t.cap > s.cap ∧ t.content = e.content ∧ Seen t [1] := by
  rw [canonical ok]
  have r5 := project_r5 law
  have path := visits_reach prior
  have pre := (finite_heads r5 ds v g sep path).1
  have post := (finite_heads r5 ds v g sep (.next path step)).1
  obtain ⟨x,a,b,c,_⟩ := head_role pre
  obtain ⟨y,d,f,h,_⟩ := back_role pre step
  obtain ⟨z,i,j,k,_⟩ := head_role post
  obtain ⟨transfer,linked,visits,larger,old,fresh,_⟩ := preserved r5 ds v g sep prior step
  have fits : t.need ≤ maxSize := by
    obtain ⟨_,_,_,rfl⟩ := step.outcome
    exact step.fits
  exact ⟨rfl,rfl,⟨x,a,b,c⟩,⟨y,d,f,h⟩,⟨z,i,j,k⟩,transfer,linked,visits,
    old,fresh,post.stable,larger,post.kept,⟨_,path1,holds1 post.toValid fits⟩⟩

theorem missing_failure : forks [1,0,1] [4] = false := by
  have both := part3
  unfold forks at *
  cases h : path [1,0,1] with
  | none => rfl
  | some x =>
    simp only [Option.any] at *
    cases e : allNextPoints graph x with
    | none => rfl
    | some ns =>
      simp only [h,e,beq_iff_eq] at both
      simp [both]
end CRust.ResourceCFG.L1a
