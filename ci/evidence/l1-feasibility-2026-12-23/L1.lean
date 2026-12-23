import L0Accept

namespace CRust.ResourceCFG.L1
open AllocationHistory
abbrev Bytes := List UInt8
def maxSize : Nat := 18446744073709551615

-- A closed projection of a single exclusive direct loan. The outside
-- frame contains only incoming identities. Created names start at 0.
structure Frame where
  root : AllocationName
  inst : Nat
  outside : Nat → Option AllocationName
  src : Bytes
  srcBase : Nat
  readable : Nat

structure State where
  frame : Frame
  address : Nat
  gen : Nat
  cap : Nat
  len : Nat
  init : Nat
  -- Snapshot of just the first len bytes. No claim about the tail.
  content : Bytes

def ticket : Nat → AllocationName
  | 0 => .incoming 1
  | n+1 => .created n

def past : Nat → List AllocationName
  | 0 => []
  | n+1 => ticket n :: past n

def State.child (s : State) := ticket s.gen
def State.need (s : State) := s.len + s.frame.src.length

theorem distinct {i j : Nat} (h : ticket i = ticket j) : i = j := by
  cases i <;> cases j <;> simp_all [ticket]

theorem retired (n : Nat) (k : AllocationName) :
    k ∈ past n ↔ ∃ i < n, ticket i = k := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i = n
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨i,by omega,rfl⟩

theorem current_live (n : Nat) : ticket n ∉ past n := by
  intro h
  obtain ⟨i,hi,eq⟩ := (retired n _).mp h
  exact (Nat.ne_of_lt hi) (distinct eq)

theorem once (n : Nat) : (past n).Nodup := by
  induction n with
  | zero => simp [past]
  | succ n ih => exact List.nodup_cons.mpr ⟨current_live n, ih⟩

structure Valid (s : State) : Prop where
  size : s.len ≤ s.init
  bound : s.init ≤ s.cap
  positive : 0 < s.cap
  width : s.cap ≤ maxSize
  logical : s.content.length = s.len
  source : s.frame.src.length ≤ s.frame.readable
  sourceWidth : s.frame.src.length ≤ maxSize
  root : s.frame.root = .incoming 0
  isolated : ∀ i a, s.frame.outside i = some a → ∃ j, a = .incoming j ∧ j ≠ 1

structure Head (e s : State) (n : Nat) : Prop extends Valid s where
  stable : s.frame = e.frame
  epoch : s.gen = n
  length : s.len = e.len
  mono : e.cap ≤ s.cap
  kept : s.content = e.content

theorem establish {e : State} (v : Valid e) (g : e.gen = 0) : Head e e 0 :=
  ⟨v,rfl,g,rfl,Nat.le_refl _,rfl⟩

theorem isolation {e s n} (h : Head e s n) :
    s.frame = e.frame ∧ s.child ≠ s.frame.root ∧
    ∀ i, s.frame.outside i ≠ some s.child := by
  refine ⟨h.stable, ?_, ?_⟩
  · rw [h.root]; unfold State.child; cases s.gen <;> simp [ticket]
  · intro i hi
    obtain ⟨j,eq,ne⟩ := h.isolated i _ hi
    unfold State.child at eq
    cases z : s.gen <;> simp_all [ticket]

-- Allocator outcome is independent of the content law. Its output bytes
-- are the observed initialized prefix up to the old logical length.
abbrev Success := State → Nat → Nat → Bytes → Prop

def R5 (alloc : Success) : Prop :=
  ∀ s d addr bs, Valid s → alloc s d addr bs →
    bs.take (min s.cap d) = s.content.take (min s.cap d)

def grow (s : State) (addr : Nat) (bs : Bytes) : State :=
  { s with address := addr, gen := s.gen + 1, cap := s.cap * 2,
           init := min s.len (s.cap * 2), content := bs.take s.len }

theorem retire_replace (s : State) (a : Nat) (b : Bytes) :
    (grow s a b).child = .created s.gen ∧
    past (grow s a b).gen = s.child :: past s.gen ∧
    s.child ≠ (grow s a b).child ∧ (past (grow s a b).gen).Nodup := by
  refine ⟨rfl,rfl,?_,once _⟩
  intro eq
  have bad : s.gen = s.gen + 1 := distinct eq
  omega

theorem r5_transfer {s d a b} {alloc : Success} (ok : R5 alloc)
    (v : Valid s) (call : alloc s d a b) (g : s.cap ≤ d) :
    b.take s.len = s.content := by
  have le := Nat.le_trans v.size v.bound
  have h := congrArg (List.take s.len) (ok s d a b v call)
  rw [List.take_take, List.take_take, Nat.min_eq_left g, Nat.min_eq_left le,
      List.take_of_length_le (Nat.le_of_eq v.logical)] at h
  exact h

theorem back {e s n a b} {alloc : Success} (ok : R5 alloc) (h : Head e s n)
    (guard : s.cap ≤ maxSize / 2) (call : alloc s (s.cap * 2) a b) :
    Head e (grow s a b) (n+1) := by
  have eq := r5_transfer ok h.toValid call (by omega)
  have := h.size
  have := h.bound
  have := h.positive
  have := h.mono
  refine ⟨⟨?_,?_,?_,?_,?_,h.source,h.sourceWidth,h.root,h.isolated⟩,
    h.stable,congrArg Nat.succ h.epoch,h.length,?_,eq.trans h.kept⟩
  all_goals simp only [grow,eq,h.logical] <;> omega

-- Both ranges use mathematical addresses. Accessibility and source
-- stability remain caller obligations, including for a zero-length copy.
def Apart (s : State) : Prop :=
  s.frame.srcBase + s.frame.src.length ≤ s.address ∨
  s.address + s.cap ≤ s.frame.srcBase

def DisjointResults (alloc : Success) : Prop :=
  ∀ s a b, Valid s → Apart s → alloc s (s.cap * 2) a b → Apart (grow s a b)

-- Standard disjoint memcpy on a logical sequence, before projecting
-- back to the initialized logical bytes of the destination.
def splice (dst src : Bytes) (off : Nat) :=
  dst.take off ++ src ++ dst.drop (off + src.length)

def finish (s : State) : State :=
  {s with content := splice s.content s.frame.src s.len, len := s.need, init := s.need}

theorem copy_effect {s : State} (v : Valid s) (room : s.need ≤ s.cap) (sep : Apart s) :
    Valid (finish s) ∧ (finish s).content = s.content ++ s.frame.src ∧
    (finish s).content.take s.len = s.content ∧
    (finish s).content.drop s.len = s.frame.src ∧
    (finish s).child = s.child ∧ (finish s).frame = s.frame ∧
    (s.frame.srcBase + s.frame.src.length ≤ s.address + s.len ∨
      s.address + s.need ≤ s.frame.srcBase) := by
  have eq : (finish s).content = s.content ++ s.frame.src := by
    have le : s.content.length ≤ s.len + s.frame.src.length := by rw [v.logical]; omega
    simp [finish, splice, List.take_of_length_le (Nat.le_of_eq v.logical), List.drop_eq_nil_of_le le]
  refine ⟨⟨Nat.le_refl _,room,v.positive,v.width,?_,v.source,v.sourceWidth,v.root,v.isolated⟩,
    eq,?_,?_,rfl,rfl,?_⟩
  · rw [eq,List.length_append,v.logical]; rfl
  · rw [eq,← v.logical,List.take_left]
  · rw [eq,← v.logical,List.drop_left]
  · unfold Apart at sep; omega

-- One transition includes the two sequential installation stores.
-- No cut inside that pending window. NULL is always possible.
structure Step (alloc : Success) (s t : State) : Prop where
  fits : s.need ≤ maxSize
  more : s.cap < s.need
  safe : s.cap ≤ maxSize / 2
  outcome : ∃ a b, alloc s (s.cap * 2) a b ∧ t = grow s a b

inductive Reach (alloc : Success) (e : State) : Nat → State → Prop
  | start : Reach alloc e 0 e
  | next {n s t} : Reach alloc e n s → Step alloc s t → Reach alloc e (n+1) t

inductive Stop : State → Int → State → Prop
  | sum {s : State} : maxSize - s.len < s.frame.src.length → Stop s (-1) s
  | capacity {s : State} : s.need ≤ maxSize → s.cap < s.need → maxSize / 2 < s.cap → Stop s (-1) s
  | null {s : State} : s.need ≤ maxSize → s.cap < s.need → s.cap ≤ maxSize / 2 → Stop s (-1) s
  | copy {s : State} : s.need ≤ maxSize → s.need ≤ s.cap → Stop s 0 (finish s)

def Returns (alloc : Success) (e : State) (n : Nat) (r : Int) (t : State) :=
  ∃ s, Reach alloc e n s ∧ Stop s r t

theorem finite_heads {alloc : Success} {e s n} (ok : R5 alloc) (ds : DisjointResults alloc)
    (v : Valid e) (entry : e.gen = 0) (sep : Apart e) (path : Reach alloc e n s) :
    Head e s n ∧ Apart s := by
  induction path with
  | start => exact ⟨establish v entry,sep⟩
  | next path step ih =>
    obtain ⟨a,b,call,rfl⟩ := step.outcome
    exact ⟨back ok ih.1 step.safe call,ds _ _ _ ih.1.toValid ih.2 call⟩

theorem failure {s t : State} (stop : Stop s (-1) t) : t = s := by
  cases stop <;> rfl

structure Post (e : State) (n : Nat) (r : Int) (t : State) : Prop extends Valid t where
  frame : t.frame = e.frame
  current : t.child = ticket n
  unique : t.child ∉ past n
  released : (past n).Nodup
  cap : e.cap ≤ t.cap
  original : t.content.take e.len = e.content
  result : (r = -1 ∧ t.len = e.len ∧ t.content = e.content) ∨
    (r = 0 ∧ t.len = e.need ∧ t.content = e.content ++ e.frame.src ∧
      t.content.drop e.len = e.frame.src)

theorem failed_post {e s n} (h : Head e s n) : Post e n (-1) s := by
  have child : s.child = ticket n := congrArg ticket h.epoch
  refine ⟨h.toValid,h.stable,child,child.symm ▸ current_live n,once n,h.mono,?_,
    Or.inl ⟨rfl,h.length,h.kept⟩⟩
  rw [← h.length,List.take_of_length_le (Nat.le_of_eq h.logical),h.kept]

theorem success_post {e s n} (h : Head e s n) (room : s.need ≤ s.cap) (sep : Apart s) :
    Post e n 0 (finish s) := by
  obtain ⟨v,eq,kept,src,ch,fr,_⟩ := copy_effect h.toValid room sep
  have child := ch.trans (congrArg ticket h.epoch)
  refine ⟨v,fr.trans h.stable,child,?_,once n,h.mono,?_,Or.inr ⟨rfl,?_,?_,?_⟩⟩
  · rw [child]; exact current_live n
  · rw [← h.length,kept,h.kept]
  · change s.need = e.need
    simp [State.need,h.length,h.stable]
  · rw [eq,h.kept,h.stable]
  · rw [← h.length,src,h.stable]

theorem partial_correct {alloc : Success} {e n r t} (ok : R5 alloc) (ds : DisjointResults alloc)
    (v : Valid e) (entry : e.gen = 0) (sep : Apart e) (run : Returns alloc e n r t) :
    Post e n r t := by
  obtain ⟨s,path,stop⟩ := run
  obtain ⟨h,disjoint⟩ := finite_heads ok ds v entry sep path
  cases stop with
  | copy _ room => exact success_post h room disjoint
  | _ => exact failed_post h

-- External allocator compliance at the stronger, physical resize contract.
-- The witnesses are local sequences for this call, never a global heap.
def PhysicalR5 (alloc : Success) : Prop :=
  ∀ s d a b, Valid s → alloc s d a b →
    ∃ old new : Bytes, old.length = s.cap ∧ new.length = d ∧
      old.take s.len = s.content ∧ b = new.take s.len ∧
      new.take (min s.cap d) = old.take (min s.cap d)

theorem project_r5 {alloc} (law : PhysicalR5 alloc) : R5 alloc := by
  intro s d a b v call
  obtain ⟨old,new,_,_,ho,rfl,eq⟩ := law s d a b v call
  rw [← ho,List.take_take,List.take_take,Nat.min_comm (min s.cap d)]
  simpa only [List.take_take] using congrArg (List.take s.len) eq

-- Resource cut: retain the actual frame and the generation and capacity
-- columns. Forget the numerical address and stronger initialization.
structure CutView where
  epoch : Nat
  extent : Nat
  live : AllocationName
  logical : Bytes

def view (e : State) (n c : Nat) : CutView := ⟨n,c,ticket n,e.content⟩

def Covers (e : State) (q : CutView) (s : State) :=
  Head e s q.epoch ∧ s.cap = q.extent ∧ s.child = q.live ∧
  s.content = q.logical ∧ q.live ∉ past q.epoch

theorem abstract_head {e s n} (h : Head e s n) : Covers e (view e n s.cap) s :=
  ⟨h,rfl,congrArg ticket h.epoch,h.kept,current_live n⟩

theorem successor {alloc e q s t} (ok : R5 alloc) (rep : Covers e q s)
    (edge : Step alloc s t) :
    Covers e (view e (q.epoch+1) (q.extent*2)) t ∧
    q.live ∈ past (q.epoch+1) ∧ t.cap ≤ maxSize ∧ s.cap < t.cap := by
  obtain ⟨h,cap,id,_,_⟩ := rep
  obtain ⟨a,b,call,rfl⟩ := edge.outcome
  have next := back ok h edge.safe call
  have pos := h.positive
  refine ⟨?_,?_,next.width,?_⟩
  · rw [← cap]; exact abstract_head next
  · rw [past,← id,State.child,h.epoch]; exact List.mem_cons_self
  · simp only [grow]; omega

theorem first_only {alloc e s n} (path : Reach alloc e (n+1) s) :
    s.need ≤ maxSize := by
  cases path with
  | next pre step =>
    obtain ⟨a,b,_,rfl⟩ := step.outcome
    exact step.fits

-- Real M3/M4 edge and pending window, conditional on the checked
-- program/slot bindings. No manufactured allocator outcome.
theorem edge_link {alloc : Success} {s : State} {p : Program} {e : EntryRecord}
    {h : AllocationHistory} {oldLive root : LiveAllocation} {c t a old new yes no addr bs bounds}
    (law : R5 alloc) (valid : Valid s) (call : alloc s (s.cap * 2) addr bs)
    (bounded : h.Bounded) (ct : c ≠ t) (gen : h.next = s.gen)
    (entry : p.entryRecord = some e) (r5 : e.prefixPreserved = true)
    (receiver : h.live e.root = some root) (child : h.live c = some oldLive)
    (id : oldLive.identity = s.child) (init : h.prefixBounds s.child = some bounds) :
    let op := Term.resizeChild c t a old new yes no
    let out := h.afterEdge p 0 op
    let next := grow s addr bs
    h.afterEdge p 1 op = h ∧ out.live c = none ∧
    (∃ x, out.live t = some x ∧ x.identity = next.child) ∧
    out.next = next.gen ∧ out.Bounded ∧
    out.pending = some ⟨root.identity,c,s.child,next.child,e.inst⟩ ∧
    out.prefixBounds next.child = some bounds ∧
    next.content = s.content ∧ (∀ i x, h.live i = some x → x.identity ≠ next.child) := by
  dsimp only
  obtain ⟨gone,⟨x,tmp,fresh,_⟩,distinct,supply,_⟩ :=
    resizeChild_success_history (p:=p) (a:=a) (old:=old) (new:=new) (yes:=yes) (no:=no) bounded ct
  have newId : (grow s addr bs).child = .created h.next := by rw [gen]; rfl
  refine ⟨resizeChild_failure_history ..,gone,⟨x,tmp,fresh.trans newId.symm⟩,
    supply.trans (congrArg Nat.succ gen),afterEdge_bounded bounded _ _,?_,?_,
    r5_transfer law valid call (by omega),?_⟩
  · simp [afterEdge,withPrefix,withPending,entry,receiver,child,id,newId]
  · rw [resizeChild_success_prefix,newId]; simp [entry,r5,child,id,init,guard]
  · rw [newId]; exact distinct

theorem failed_edge {p s c t a old new fresh failed yes no} (h : AllocationHistory)
    (run : resizeChildStores p s c t a old new = some (fresh,failed)) :
    h.afterEdge p 1 (.resizeChild c t a old new yes no) = h ∧
    ∀ j, j ≠ t → failed[j]? = s[j]? :=
  ⟨resizeChild_failure_history ..,resizeChild_failure_preserves run⟩

theorem installed {p f h backing member k rel inst pend pr bounds}
    (pending : f.history.pending = some pr)
    (old : h.prefixBounds pr.replacement = some bounds)
    (ok : storeValueBookkeeping p f h backing member k = some (rel,inst,pend)) :
    pend = none ∧ rel pr.child = some (pr.receiver,member) ∧
    (∃ proj, inst pr.child = some (pr.receiver,proj,pr.replacement)) ∧
    dischargePrefix f h k pr.replacement = some (bounds ++ [k]) ∧
    ∀ j, j ≠ pr.child → rel j = h.related j ∧ inst j = h.installed j := by
  obtain ⟨done,_,_,_,proj,_,_,_,_,_,_,_,_,_,_,_,_,_,related,installed,frame⟩ := discharge pending ok
  exact ⟨done,related,⟨proj,installed⟩,by rw [dischargePrefix_pending pending]; simp [old],frame⟩

-- Reuse scalar checking and exact invocation/visit linkage, never
-- the scalar-only fixed-store rebind as a resource projection.
theorem checked_growth {plan store rows env goals row point z} {alloc : Success}
    {s : State} {a b} (cert : Cut.Checked plan store rows env goals)
    (member : row ∈ goals)
    (meaning : GraphArithmetic.value row env = (s.cap : Int) - (maxSize / 2 : Nat))
    (mul : Cut.Result plan point (↑(s.cap * 2 : Nat)))
    (recorded : Cut.Result plan point z)
    (fits : s.need ≤ maxSize) (more : s.cap < s.need)
    (call : alloc s z.toNat a b) :
    Step alloc s (grow s a b) ∧ z = ↑(s.cap * 2 : Nat) ∧ s.cap * 2 ≤ maxSize := by
  have bound := Cut.checked_sound cert row member
  rw [meaning] at bound
  have eq := Cut.result_unique recorded mul
  simp [eq] at call
  exact ⟨⟨fits,more,by omega,⟨a,b,call,rfl⟩⟩,eq,by omega⟩

theorem later_failure {alloc : Success} {e n s} (ok : R5 alloc) (ds : DisjointResults alloc)
    (v : Valid e) (entry : e.gen = 0) (sep : Apart e) (run : Returns alloc e (n+1) (-1) s) :
    s.cap > e.cap ∧ s.len = e.len ∧ s.content = e.content ∧ s.child ≠ e.child ∧
    e.child ∈ past (n+1) := by
  obtain ⟨prev,path,stop⟩ := run
  have eq := failure stop
  subst s
  obtain ⟨h,_⟩ := finite_heads ok ds v entry sep path
  refine ⟨?_,h.length,h.kept,?_,(retired _ _).mpr ⟨0,by omega,by rw [State.child,entry]⟩⟩
  · cases path with
    | next pre edge =>
      obtain ⟨old,_⟩ := finite_heads ok ds v entry sep pre
      have growth := (successor ok (abstract_head old) edge).2.2.2
      have := old.mono
      omega
  · rw [State.child,State.child,h.epoch,entry]
    simp [ticket]

-- A concrete compliant example with same-address replacement.
def sameAddress : Success := fun s d a b =>
  s.cap ≤ d ∧ a = s.address ∧ s.frame.srcBase + s.frame.src.length ≤ a ∧ b = s.content

theorem example_r5 : PhysicalR5 sameAddress := by
  intro s d a b v call
  obtain ⟨le,_,_,rfl⟩ := call
  let old := s.content ++ List.replicate (s.cap - s.len) (0 : UInt8)
  let new := old ++ List.replicate (d - s.cap) (0 : UInt8)
  have size := Nat.le_trans v.size v.bound
  have ho : old.length = s.cap := by simp [old,v.logical]; omega
  have hn : new.length = d := by simp only [new,List.length_append,ho,List.length_replicate]; omega
  have prefixEq : old.take s.len = s.content := by
    unfold old; rw [← v.logical,List.take_left]
  refine ⟨old,new,ho,hn,prefixEq,?_,?_⟩
  · unfold new; rw [List.take_append_of_le_length (by omega : s.len ≤ old.length),prefixEq]
  · unfold new; rw [Nat.min_eq_left le,← ho,List.take_left,List.take_of_length_le (Nat.le_refl _)]

theorem example_disjoint : DisjointResults sameAddress := by
  intro s a b _ _ call
  exact Or.inl call.2.2.1

def ex (src : Bytes) : State :=
  ⟨⟨.incoming 0,7,fun _ => none,src,1,src.length⟩,100,0,1,1,1,[42]⟩
def s0 := ex [10,11,12]
def s1 := grow s0 100 [42]
def s2 := grow s1 100 [42]

theorem ex_valid (src : Bytes) (small : src.length ≤ 3) : Valid (ex src) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [ex,maxSize] <;> omega

theorem witness {s n r t} (run : Returns sameAddress (ex s) n r t) (small : s.length ≤ 3) :
    Returns sameAddress (ex s) n r t ∧ Post (ex s) n r t :=
  ⟨run,partial_correct (project_r5 example_r5) example_disjoint (ex_valid s small)
    rfl (Or.inl (by simp [ex]; omega)) run⟩

theorem first_step : Step sameAddress s0 s1 :=
  ⟨by decide,by decide,by decide,⟨100,[42],by unfold sameAddress; decide,rfl⟩⟩
theorem second_step : Step sameAddress s1 s2 :=
  ⟨by decide,by decide,by decide,⟨100,[42],by unfold sameAddress; decide,rfl⟩⟩

theorem zero : Returns sameAddress (ex []) 0 0 (finish (ex [])) ∧
    Post (ex []) 0 0 (finish (ex [])) :=
  witness ⟨_,.start,.copy (by decide) (by decide)⟩ (by decide)

theorem one : let s := ex [10]; let t := grow s 100 [42]
    Returns sameAddress s 1 0 (finish t) ∧ Post s 1 0 (finish t) := by
  dsimp only
  have step : Step sameAddress (ex [10]) (grow (ex [10]) 100 [42]) :=
    ⟨by decide,by decide,by decide,⟨100,[42],by unfold sameAddress; decide,rfl⟩⟩
  exact witness ⟨_,.next .start step,.copy (by decide) (by decide)⟩ (by decide)

theorem multiple : Returns sameAddress s0 2 0 (finish s2) ∧ Post s0 2 0 (finish s2) :=
  witness ⟨_,.next (.next .start first_step) second_step,.copy (by decide) (by decide)⟩ (by decide)

theorem fail_after_growth : Returns sameAddress s0 1 (-1) s1 ∧ Post s0 1 (-1) s1 :=
  witness ⟨_,.next .start first_step,.null (by decide) (by decide) (by decide)⟩ (by decide)

theorem no_rollback : s1.address = s0.address ∧ s1.child ≠ s0.child ∧
    s1.cap > s0.cap ∧ s1.content = s0.content := by decide

def bad := grow s0 100 [99]
theorem initialized_is_insufficient :
    Valid bad ∧ bad.init = s1.init ∧ bad.cap = s1.cap ∧ bad.child = s1.child ∧
    bad.content ≠ s1.content := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,by decide⟩
  all_goals simp [bad,grow,s0,ex,maxSize] <;> decide

end CRust.ResourceCFG.L1
