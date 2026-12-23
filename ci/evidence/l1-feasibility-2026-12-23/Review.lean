import History
namespace CRust.ResourceCFG.L1

theorem extent_exact {alloc e s n} (path : Reach alloc e n s) :
    s.cap = e.cap * 2^n ∧ s.frame.inst = e.frame.inst ∧ s.len = e.len := by
  induction path with
  | start => simp
  | next _ step ih =>
    obtain ⟨a,b,_,rfl⟩ := step.outcome
    simp only [grow,ih.1,ih.2.1,ih.2.2,Nat.pow_succ,Nat.mul_assoc,and_self]

-- Replace the list of prior resize bounds by the single frozen length
-- at a cut. This lemma is about inequalities, not actual bytes.
def CoversBound (l c x : Nat) (ks : List Nat) :=
  ∀ k ∈ ks, x ≤ if k = 4 then l else c

theorem cut_prefix {l c x n : Nat} (le : l ≤ c) :
    CoversBound l c x (marks n) ↔ x ≤ l := by
  induction n with
  | zero => simp [CoversBound,marks]
  | succ n ih =>
    constructor
    · intro h
      exact ih.mp (fun k m => h k (List.mem_append_left _ m))
    · intro xl k hk
      split
      · exact xl
      · exact Nat.le_trans xl le

-- A concrete full-block observation, with no known byte values above
-- the logical length. src is a stable caller-owned sequence.
structure Observation (s : State) (dst src : Bytes) : Prop where
  extent : dst.length = s.cap
  original : dst.take s.len = s.content
  readable : s.frame.readable ≤ src.length
  actual : src.take s.frame.src.length = s.frame.src

theorem physical_exit {alloc e s n dst src} (law : PhysicalR5 alloc)
    (ds : DisjointResults alloc) (v : Valid e) (entry : e.gen = 0)
    (sep : Apart e) (path : Reach alloc e n s) (room : s.need ≤ s.cap)
    (obs : Observation s dst src) :
    let out := splice dst (src.take e.frame.src.length) e.len
    out.take e.len = e.content ∧
    (out.drop e.len).take e.frame.src.length = src.take e.frame.src.length ∧
    out.take e.need = e.content ++ e.frame.src ∧ out.length = s.cap ∧
    out.drop e.need = dst.drop e.need ∧ Post e n 0 (finish s) := by
  obtain ⟨h,apart⟩ := finite_heads (project_r5 law) ds v entry sep path
  have post := success_post h room apart
  obtain ⟨size,content,tail,appended,_,_⟩ :=
    copy_refinement h.toValid room apart dst src obs.extent obs.original obs.readable obs.actual
  let out := splice dst (src.take e.frame.src.length) e.len
  have outEq : out = splice dst (src.take s.frame.src.length) s.len := by
    simp only [out,h.stable,h.length]
  have need : e.need = s.need := by simp [State.need,h.length,h.stable]
  have old : e.len ≤ s.need := by unfold State.need; rw [h.length]; omega
  have joined : (finish s).content = e.content ++ e.frame.src := by
    rw [(copy_effect h.toValid room apart).2.1,h.kept,h.stable]
  change out.take e.len = _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,post⟩
  · have eq := congrArg (List.take e.len) content
    rw [List.take_take,Nat.min_eq_left old,post.original] at eq
    rw [outEq]; exact eq
  · change (out.drop e.len).take e.frame.src.length = _
    rw [outEq,← h.length,← h.stable,obs.actual]
    rw [obs.actual] at appended
    exact appended
  · change out.take e.need = _
    rw [outEq,need,content,joined]
  · change out.length = _
    rw [outEq]; exact size
  · change out.drop e.need = _
    rw [outEq,need]; exact tail

-- In-range addition, or the exact pre-loop refusal. No unguarded
-- machine addition is used to establish the sum.
theorem guarded_sum {s : State} (v : Valid s) :
    (maxSize - s.len < s.frame.src.length ∧ Stop s (-1) s) ∨
    (s.frame.src.length ≤ maxSize - s.len ∧ s.need ≤ maxSize) := by
  have := Nat.le_trans (Nat.le_trans v.size v.bound) v.width
  rcases Nat.lt_or_ge (maxSize - s.len) s.frame.src.length with bad | good
  · exact Or.inl ⟨bad,.sum bad⟩
  · exact Or.inr ⟨good, by unfold State.need; omega⟩

theorem branch_coverage {s : State} (fits : s.need ≤ maxSize) :
    (s.need ≤ s.cap ∧ Stop s 0 (finish s)) ∨
    (s.cap < s.need ∧ maxSize / 2 < s.cap ∧ Stop s (-1) s) ∨
    (s.cap < s.need ∧ s.cap * 2 ≤ maxSize ∧ Stop s (-1) s ∧
      ∀ (alloc : Success) a b, alloc s (s.cap*2) a b → Step alloc s (grow s a b)) := by
  by_cases room : s.need ≤ s.cap
  · exact Or.inl ⟨room,.copy fits room⟩
  have more : s.cap < s.need := by omega
  by_cases guard : s.cap ≤ maxSize / 2
  · exact Or.inr (Or.inr ⟨more,by omega,.null fits more guard,
      fun _ a b call => ⟨fits,more,guard,a,b,call,rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨more,by omega,.capacity fits more (by omega)⟩)

theorem physical_witness :
    Observation s2 [42,0,0,0] [10,11,12] ∧
    splice [42,0,0,0] [10,11,12] 1 = [42,10,11,12] ∧
    [42,0,0,0] ≠ ([42,10,11,12] : Bytes) :=
  ⟨⟨rfl,rfl,by decide,rfl⟩,rfl,by decide⟩


-- Bridge the actual M5 check to the logical copy. The correspondence
-- obligations identify rows with concrete inputs, never with an exit verdict.
theorem checked_copy {p f c off count endv src pre env s dst input}
    (checked : copyObligations p f c off count endv src = some pre)
    (v : Valid s) (obs : Observation s dst input)
    (sep : p.sourceDisjoint.contains src = true → Apart s)
    (ctx : ∀ rows, exitFacts p f = some rows → ExitPremises p f.store rows env)
    (offset : ∀ row, operandRow p f.store (.value off) = some row →
      GraphArithmetic.value row env = (s.len : Int))
    (length : ∀ row, operandRow p f.store (.value count) = some row →
      GraphArithmetic.value row env = (s.frame.src.length : Int))
    (capacity : ∀ e ch cap own, p.entryRecord = some e → e.child = some ch →
      copyCapacity p f e ch c = some (cap,own) → GraphArithmetic.value cap env = (s.cap : Int)) :
    let out := splice dst (input.take s.frame.src.length) s.len
    p.sourceUnshared.contains src = true ∧ p.sourceDisjoint.contains src = true ∧
    f.history.pending = none ∧ s.need ≤ s.cap ∧
    out.take s.need = s.content ++ s.frame.src ∧ out.drop s.need = dst.drop s.need := by
  obtain ⟨e,ch,rows,_,_,ro,rn,re,_,_,_,cap,own,entry,child,_,idle,_,disjoint,stable,_,hr,
    _,_,_,_,hc,sound,ho,hn,_,_⟩ := copy_sound checked
  obtain ⟨eq,_,le,_⟩ := sound env (ctx rows hr)
  rw [offset ro ho,length rn hn] at eq
  rw [capacity e ch cap own entry child hc] at le
  have room : s.need ≤ s.cap := by unfold State.need; omega
  obtain ⟨_,content,tail,_⟩ := copy_refinement v room (sep disjoint) dst input
    obs.extent obs.original obs.readable obs.actual
  exact ⟨stable,disjoint,idle,room,content.trans (copy_effect v room (sep disjoint)).2.1,tail⟩

end CRust.ResourceCFG.L1
