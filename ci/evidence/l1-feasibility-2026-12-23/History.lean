import L1
namespace CRust.ResourceCFG.L1
open AllocationHistory

-- Projection for history primitives only. No claim that this is a CFG.
-- root 0, child 1, temporary 2, instance 3, length 4, capacity 5.
def layout : Program := {
  slots := [], shape := none, blocks := [], receiver := some .exclusive
  entryRecord := some { root := 0, inst := 3, key := 0, alignment := 1, child := some ⟨1,2,false⟩, initialized := some 1, prefixPreserved := true }
  ownedProjections := [(⟨0,0⟩,1)]
}
def op := Term.resizeChild 1 2 3 6 7 8 9
def moved (h : AllocationHistory) :=
  (h.afterEdge layout 0 op).afterEffect (.move 2 1)
def tmpFrame (h : AllocationHistory) : BlockValues :=
  ⟨[.empty,.bytes (some 3) 5 0], moved h, [],0,0,0,0⟩
def install (h : AllocationHistory) : Option AllocationHistory := do
  let f := tmpFrame h
  let (rel,ins,pend) ← storeValueBookkeeping layout f f.history 0 2 5
  return { f.history with related := rel, installed := ins, pending := pend, prefixBounds := dischargePrefix f f.history 5 }

def marks : Nat → List Nat
  | 0 => [4]
  | n+1 => marks n ++ [5]

-- Every bound continues to cover L even after freshening the
-- nondecreasing capacity. No stale column is needed.
theorem bounds {s : State} (v : Valid s) (n : Nat) :
    4 ∈ marks n ∧ ∀ k ∈ marks n, s.len ≤ (if k = 4 then s.len else s.cap) ∧ (k = 4 ∨ k = 5) := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    refine ⟨by simp [marks,ih.1],?_⟩
    intro k hk
    simp [marks] at hk
    rcases hk with old | rfl
    · exact ih.2 _ old
    · simp [Nat.le_trans v.size v.bound]

def liveAt (n : Nat) : Nat → Option LiveAllocation
  | 0 => some ⟨.incoming 0,none,none⟩
  | 1 => some ⟨ticket n,none,none⟩
  | _ => none

structure Tracks (n : Nat) (h : AllocationHistory) : Prop where
  generation : h.next = n
  identity : h.live = liveAt n
  idle : h.pending = none
  installed : h.installed 1 = some (.incoming 0,⟨0,0⟩,ticket n)
  related : h.related 1 = some (.incoming 0,2)
  initialized : h.prefixBounds (ticket n) = some (marks n)

def initial : AllocationHistory := {
  next := 0, contentEpoch := 0, live := liveAt 0
  installed := fun i => if i = 1 then some (.incoming 0,⟨0,0⟩,ticket 0) else none
  related := fun i => if i = 1 then some (.incoming 0,2) else none
  prefixBounds := fun a => if a = ticket 0 then some [4] else none }

theorem tracked_entry : Tracks 0 initial := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem bounded {n h} (tr : Tracks n h) : h.Bounded := by
  intro i x k found name
  rw [tr.identity] at found
  rw [tr.generation]
  match i with
  | 0 => simp [liveAt] at found; subst x; cases name
  | 1 =>
    simp [liveAt] at found
    subst x
    cases n <;> simp [ticket] at name
    omega
  | _+2 => simp [liveAt] at found

theorem moved_live {n h} (tr : Tracks n h) :
    (moved h).live = liveAt (n+1) := by
  funext i
  rw [← tr.generation] at *
  match i with
  | 0 => exact congrFun tr.identity 0
  | 1 => rfl
  | 2 => rfl
  | k+3 => exact congrFun tr.identity (k+3)

theorem pending_resize {n h} (tr : Tracks n h) :
    (moved h).pending = some ⟨.incoming 0,1,ticket n,ticket (n+1),3⟩ := by
  change (do
    let e ← layout.entryRecord
    let r ← h.live e.root
    let c ← h.live 1
    pure (PendingReplacement.mk r.identity 1 c.identity (.created h.next) e.inst)) = _
  rw [tr.identity,tr.generation]
  rfl

theorem carried_prefix {n h} (tr : Tracks n h) :
    (moved h).prefixBounds (ticket (n+1)) = some (marks n) := by
  change (h.afterEdge layout 0 (.resizeChild 1 2 3 6 7 8 9)).prefixBounds _ = _
  rw [resizeChild_success_prefix,tr.generation,tr.identity]
  rw [if_pos (by rfl)]
  exact tr.initialized

theorem commit_edge {n h} (tr : Tracks n h) :
    ∃ h', install h = some h' ∧ Tracks (n+1) h' := by
  have pend := pending_resize tr
  let rel := fun j => if j = 1 then some (AllocationName.incoming 0,2) else (moved h).related j
  let ins := fun j => if j = 1 then some (AllocationName.incoming 0,OwnedProjection.mk 0 0,ticket (n+1))
                       else (moved h).installed j
  have ok : storeValueBookkeeping layout (tmpFrame h) (moved h) 0 2 5 = some (rel,ins,none) := by
    unfold storeValueBookkeeping
    simp only [tmpFrame,pend,moved_live tr]
    simp [layout,liveAt,guard,rel,ins]
  refine ⟨{ moved h with related := rel, installed := ins, pending := none, prefixBounds := dischargePrefix (tmpFrame h) (moved h) 5 },?_,?_⟩
  · unfold install
    change (storeValueBookkeeping layout (tmpFrame h) (moved h) 0 2 5 >>= _) = _
    rw [ok]
    rfl
  · refine ⟨congrArg Nat.succ tr.generation,moved_live tr,rfl,rfl,rfl,?_⟩
    exact (installed (f:=tmpFrame h) pend (carried_prefix tr) ok).2.2.2.1

inductive Chain : Nat → AllocationHistory → Prop
  | start : Chain 0 initial
  | next {n h k} : Chain n h → install h = some k → Chain (n+1) k

theorem chain_sound {n h} (path : Chain n h) : Tracks n h := by
  induction path with
  | start => exact tracked_entry
  | next _ step ih =>
    obtain ⟨k,eq,tr⟩ := commit_edge ih
    rw [step] at eq
    cases eq
    exact tr

theorem coverage {alloc e s n} (path : Reach alloc e n s) :
    ∃ h, Chain n h ∧ Tracks n h ∧ h.afterEdge layout 1 op = h := by
  induction path with
  | start => exact ⟨_,.start,tracked_entry,resizeChild_failure_history ..⟩
  | next _ _ ih =>
    obtain ⟨h,prior,tr,_⟩ := ih
    obtain ⟨next,ok,t⟩ := commit_edge tr
    exact ⟨next,.next prior ok,t,resizeChild_failure_history ..⟩

-- Concrete block splice with arbitrary unobserved suffix. Source is the
-- immutable readable region of the argument, clipped to the call length.
theorem copy_refinement {s : State} (v : Valid s) (room : s.need ≤ s.cap) (sep : Apart s)
    (dst src : Bytes) (extent : dst.length = s.cap)
    (old : dst.take s.len = s.content)
    (readable : s.frame.readable ≤ src.length)
    (region : src.take s.frame.src.length = s.frame.src) :
    let written := splice dst (src.take s.frame.src.length) s.len
    written.length = s.cap ∧ written.take s.need = (finish s).content ∧
    written.drop s.need = dst.drop s.need ∧
    (written.drop s.len).take s.frame.src.length = s.frame.src ∧
    s.frame.src.length ≤ src.length ∧
    (s.frame.srcBase + s.frame.src.length ≤ s.address + s.len ∨
     s.address + s.need ≤ s.frame.srcBase) := by
  obtain ⟨_,eq,_,_,_,_,nonoverlap⟩ := copy_effect v room sep
  have n : (s.content ++ s.frame.src).length = s.need := by
    rw [List.length_append,v.logical]; rfl
  dsimp only
  rw [region,splice,old]
  refine ⟨?_,?_,?_,?_,Nat.le_trans v.source readable,nonoverlap⟩
  · rw [List.length_append,n,List.length_drop,extent]
    unfold State.need at *
    omega
  · rw [eq,← n,List.take_left]
  · change ((s.content ++ s.frame.src) ++ dst.drop s.need).drop s.need = _
    rw [← n,List.drop_left]
  · rw [List.append_assoc,← v.logical,List.drop_left,List.take_left]

theorem separated {s : State} (v : Valid s) (sep : Apart s) (room : s.need ≤ s.cap) :
    s.frame.src.length ≤ s.frame.readable ∧
    (s.frame.srcBase + s.frame.src.length ≤ s.address + s.len ∨
      s.address + s.need ≤ s.frame.srcBase) :=
  ⟨v.source,(copy_effect v room sep).2.2.2.2.2.2⟩

theorem finite_return {alloc : Success} {e n r t} (external : PhysicalR5 alloc)
    (ds : DisjointResults alloc) (v : Valid e) (entry : e.gen = 0)
    (sep : Apart e) (run : Returns alloc e n r t) :
    Post e n r t ∧
    ∃ h, Chain n h ∧ Tracks n h ∧ h.Bounded ∧
      h.live 1 = some ⟨t.child,none,none⟩ ∧
      h.installed 1 = some (.incoming 0,⟨0,0⟩,t.child) ∧
      h.afterEdge layout 1 op = h ∧
      h.prefixBounds t.child = some (marks n) ∧
      (∀ k ∈ marks n, e.len ≤ if k = 4 then e.len else t.cap) := by
  have post := partial_correct (project_r5 external) ds v entry sep run
  obtain ⟨s,path,stop⟩ := run
  obtain ⟨h,chain,tr,failed⟩ := coverage path
  refine ⟨post,h,chain,tr,bounded tr,?_,?_,failed,?_,?_⟩
  · rw [post.current,tr.identity]; rfl
  · rw [post.current]; exact tr.installed
  · rw [post.current]; exact tr.initialized
  · intro k _
    have := Nat.le_trans v.size v.bound
    have := post.cap
    split <;> omega

theorem null_after_one :
    ∃ h, Chain 1 h ∧ Tracks 1 h ∧ h.afterEdge layout 1 op = h ∧
      s1.content = [42] ∧ s1.cap = 2 ∧ s1.child = .created 0 := by
  obtain ⟨h,path,tr,_,_,_,null,_⟩ :=
    (finite_return example_r5 example_disjoint (ex_valid _ (by decide)) rfl
      (Or.inl (by decide)) fail_after_growth.1).2
  exact ⟨h,path,tr,null,rfl,rfl,rfl⟩

theorem exact_append : (finish s2).content = [42,10,11,12] ∧
    (finish s2).len = 4 ∧ (finish s2).cap = 4 ∧
    (finish s2).child = .created 1 ∧ past 2 = [.created 0,.incoming 1] := by decide

def corrupt : Success := fun s d a b =>
  s.cap ≤ d ∧ a = s.address ∧ s.frame.srcBase + s.frame.src.length ≤ a ∧ b = [99]

theorem bad_trace : DisjointResults corrupt ∧ Returns corrupt s0 1 (-1) bad ∧
    Valid bad ∧ bad.init = s1.init ∧ ¬ Post s0 1 (-1) bad ∧ ¬ R5 corrupt := by
  have step : Step corrupt s0 bad :=
    ⟨by decide,by decide,by decide,⟨100,[99],by unfold corrupt; decide,rfl⟩⟩
  refine ⟨fun _ _ _ _ _ h => Or.inl h.2.2.1,⟨_,.next .start step,.null (by decide)
    (by decide) (by decide)⟩,initialized_is_insufficient.1,rfl,?_,?_⟩
  · intro post
    exact (by decide : bad.content.take s0.len ≠ s0.content) post.original
  · intro law
    have mismatch := law s0 2 100 [99] (ex_valid _ (by decide)) (by unfold corrupt; decide)
    exact (by decide : ([99] : Bytes).take (min s0.cap 2) ≠ s0.content.take (min s0.cap 2)) mismatch

end CRust.ResourceCFG.L1
