import Valuation
namespace CRust.ResourceCFG.L1a
open L1 GraphArithmetic
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- Only this typed specialization. All proof obligations are computed
-- on the graph after checking exact identity, never supplied by a caller.
structure Packet where
  cfg : Program
  fromPC : Nat
  toPC : Nat
  -- carried bindings: length, current capacity, input length.
  columns : List Nat
  -- only scratch values live at the cut, forgotten on re-entry
  clear : List Nat
  deriving DecidableEq

def packet : Packet := ⟨graph,4,1,[4,5,8],[7,15,16,17]⟩
def accept (p : Packet) := decide (p = packet) && segment
theorem accepts : accept packet = true := by simp [accept,admitted]
theorem canonical {p} (h : accept p = true) : p = packet :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

-- The context is read from the actual store returned along these
-- successor indices. A missing successor cannot represent a state.
def Seen (s : State) (is : List Nat) :=
  ∃ rows, context is = some rows ∧ Holds rows (valuation s)

def canGrow (s : State) := s.need ≤ maxSize ∧ s.cap < s.need ∧ s.cap ≤ maxSize / 2

theorem seen_guard {s is r rs} (h : Seen s is) (eq : context is = some rs)
    (m : r ∈ rs) : value r (valuation s) ≤ 0 := by
  obtain ⟨rows,d,ok⟩ := h
  rw [eq] at d
  cases d
  exact ok _ m

theorem sum_bad {s} (h : Seen s [0]) : maxSize - s.len < s.frame.src.length := by
  have a := seen_guard (r:=r3) h path0 (by simp [c0])
  have b := seen_guard (r:=r5) h path0 (by simp [c0])
  simp [value,CInt.Affine.dot,r3,r5,valuation,maxSize] at a b
  unfold maxSize
  omega

theorem enough {s} (h : Seen s [1,1]) : s.need ≤ maxSize ∧ s.need ≤ s.cap := by
  have a := seen_guard (r:=r19) h path3 (by simp [c3])
  have b := seen_guard (r:=r18) h path3 (by simp [c3])
  simp [value,CInt.Affine.dot,r19,r18,valuation] at a b
  unfold State.need maxSize
  constructor <;> omega

theorem cap_bad {s} (h : Seen s [1,0,0]) :
    s.need ≤ maxSize ∧ s.cap < s.need ∧ maxSize / 2 < s.cap := by
  have a := seen_guard (r:=r16) h path4 (by simp [c4])
  have b := seen_guard (r:=r18) h path4 (by simp [c4])
  have c := seen_guard (r:=r20) h path4 (by simp [c4])
  simp [value,CInt.Affine.dot,r16,r18,r20,valuation] at a b c
  unfold State.need maxSize
  refine ⟨?_,?_,?_⟩ <;> omega

theorem guard_ok {s} (h : Seen s [1,0,1]) : canGrow s := by
  have a := seen_guard (r:=r16) h path5 (by simp [c5])
  have b := seen_guard (r:=r18) h path5 (by simp [c5])
  have c := seen_guard (r:=r21) h path5 (by simp [c5])
  simp [value,CInt.Affine.dot,r16,r18,r21,valuation] at a b c
  unfold canGrow State.need maxSize
  refine ⟨?_,?_,?_⟩ <;> omega

def allocSite (s : State) := Seen s [1] ∧ Seen s [1,0] ∧ Seen s [1,0,1]

theorem dispatch {s : State} (v : L1.Valid s) (h : canGrow s) : allocSite s :=
  ⟨⟨_,path1,holds1 v h.1⟩,⟨_,path2,holds2 v ⟨h.1,h.2.1⟩⟩,⟨_,path5,holds5 v h⟩⟩

-- Extract result and transfer the valuation. Re-create the empty
-- scratch area in a fresh head instead of appending to the old store.
def Carry (src dst : State) :=
  valuation dst 4 = valuation src 4 ∧ valuation dst 8 = valuation src 8 ∧
  valuation dst 5 = valuation src 17 ∧ dst.frame = src.frame ∧
  dst.gen = src.gen + 1 ∧ dst.content = src.content

theorem carry {alloc : Success} {s t} (law : R5 alloc) (v : L1.Valid s)
    (step : Step alloc s t) : Carry s t := by
  obtain ⟨a,b,ok,rfl⟩ := step.outcome
  refine ⟨rfl,rfl,?_,rfl,rfl,r5_transfer law v ok (by omega)⟩
  simp [valuation,grow,Nat.mul_comm,Int.mul_comm]

-- A resource link ties the symbolic incoming role to the current
-- concrete generation. The proof uses the actual M3/M4 history chain.
def Linked (e s : State) (n : Nat) :=
  Covers e (view e n s.cap) s ∧
  ∃ h, L1.Chain n h ∧ Tracks n h ∧ h.live 1 = some ⟨s.child,none,none⟩ ∧
    h.prefixBounds s.child = some (marks n) ∧ h.pending = none

theorem link {e s n alloc} (path : L1.Reach alloc e n s) (inv : Head e s n) :
    Linked e s n := by
  obtain ⟨h,run,tr,_⟩ := coverage path
  have eq : s.child = ticket n := congrArg ticket inv.epoch
  refine ⟨abstract_head inv,h,run,tr,?_,?_,tr.idle⟩
  · rw [tr.identity,eq]; rfl
  · rw [eq]; exact tr.initialized

-- Each abstract segment observes actual effects and both allocator
-- edges. A null result discharges the current generation, never a
-- fabricated entry allocation. Return codes come from the checked blocks.
inductive ExitAt : State → Int → State → Prop
  | overflow {s} : Seen s [0] → checkedReturn [0] (-1) 4 = true → ExitAt s (-1) s
  | limit {s} : Seen s [1] → Seen s [1,0] → Seen s [1,0,0] →
      checkedReturn [1,0,0] (-1) 4 = true → ExitAt s (-1) s
  | null {s} : allocSite s → Seen s [1,0,1,1] → checkedReturn [1,0,1,1] (-1) 4 = true →
      ExitAt s (-1) s
  | copied {s} : Seen s [1] → Seen s [1,1] → checkedReturn [1,1] 0 16 = true →
      ExitAt s 0 (finish s)

theorem exit_iff {s r t} (v : L1.Valid s) : ExitAt s r t ↔ Stop s r t := by
  constructor
  · intro run
    cases run with
    | overflow h _ => exact .sum (sum_bad h)
    | limit _ _ h _ => exact .capacity (cap_bad h).1 (cap_bad h).2.1 (cap_bad h).2.2
    | null site _ _ =>
      have g := guard_ok site.2.2
      exact .null g.1 g.2.1 g.2.2
    | copied _ h _ => exact .copy (enough h).1 (enough h).2
  · intro run
    cases run with
    | sum h => exact .overflow ⟨_,path0,holds0 v h⟩ part7
    | capacity fits more hi => exact .limit ⟨_,path1,holds1 v fits⟩ ⟨_,path2,holds2 v ⟨fits,more⟩⟩ ⟨_,path4,holds4 v ⟨fits,more,hi⟩⟩ part8
    | null fits more safe => exact .null (dispatch v ⟨fits,more,safe⟩) ⟨_,path6,holds6 v ⟨fits,more,safe⟩⟩ part9
    | copy fits room => exact .copied ⟨_,path1,holds1 v fits⟩ ⟨_,path3,holds3 v room⟩ part10

inductive Visits (alloc : Success) (e : State) : Nat → State → Prop
  | initial : Visits alloc e 0 e
  | repeatCut {s n a b} : Visits alloc e n s → allocSite s →
      alloc s (valuation s 17).toNat a b → Seen s [1,0,1,0] → Seen s [1,0,1,0,0] →
      backReady = true → Seen (grow s a b) [1] →
      Visits alloc e (n+1) (grow s a b)

theorem doubled (s : State) : (valuation s 17).toNat = s.cap * 2 := by
  simp [valuation]; omega

theorem visits_reach {alloc e n s} (run : Visits alloc e n s) : L1.Reach alloc e n s := by
  induction run with
  | initial => exact .start
  | repeatCut _ site call _ _ _ _ ih =>
    have g := guard_ok site.2.2
    rw [doubled] at call
    exact .next ih ⟨g.1,g.2.1,g.2.2,_,_,call,rfl⟩

theorem covered {alloc e s n} (law : R5 alloc) (ds : DisjointResults alloc)
    (v : L1.Valid e) (entryGen : e.gen = 0) (sep : Apart e) (path : L1.Reach alloc e n s) :
    Visits alloc e n s := by
  induction path with
  | start => exact .initial
  | @next n s t pre step ih =>
    obtain ⟨prior,_⟩ := finite_heads law ds v entryGen sep pre
    have g : canGrow s := ⟨step.fits,step.more,step.safe⟩
    obtain ⟨a,b,call,rfl⟩ := step.outcome
    have next := back law prior g.2.2 call
    have fits : (grow s a b).need ≤ maxSize := step.fits
    exact .repeatCut ih (dispatch prior.toValid g) (by rw [doubled]; exact call)
      ⟨_,path7,holds7 prior.toValid g⟩ ⟨_,path8,holds8 prior.toValid g⟩ part6
      ⟨_,path1,holds1 next.toValid fits⟩

-- Extract role identities from the actual checked stores, then lift them
-- to the current lifetime supply. The two roles cannot alias.
def role (n : Nat) : AllocationName → AllocationName
  | .incoming 1 => ticket n
  | .created i => .created (n+i)
  | other => other

theorem observe {q g k bs} (ok : atCut q g k bs = true) :
    ∃ x, q = some x ∧ x.pc = 1 ∧ x.history.next = g ∧
      (x.history.live 1).map (·.identity) = some (ticket g) ∧
      x.history.prefixBounds (ticket g) = some bs := by
  cases q with
  | none => cases ok
  | some x =>
    simp only [atCut,Option.any,bound,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    exact ⟨x,rfl,ok.1.1.1.1,ok.2.1.1.1.2,ok.2.1.1.2,ok.2.1.2⟩

theorem head_role {e s n} (inv : Head e s n) :
    ∃ x, cut = some x ∧ x.pc = 1 ∧
      (x.history.live 1).map (fun c => role n c.identity) = some s.child ∧
      x.history.prefixBounds (.incoming 1) = some [4] := by
  obtain ⟨x,d,atHead,_,live,bs⟩ := observe (Bool.and_eq_true_iff.mp part5).1
  refine ⟨x,d,atHead,?_,bs⟩
  have eq := congrArg (Option.map (role n)) live
  rw [Option.map_map] at eq
  rw [State.child,inv.epoch]
  exact eq

theorem back_role {e s t n alloc} (inv : Head e s n) (step : Step alloc s t) :
    ∃ x, successful = some x ∧ x.pc = 1 ∧
      (x.history.live 1).map (fun c => role n c.identity) = some t.child ∧
      x.history.prefixBounds (.created 0) = some [4,17] ∧ s.child ≠ t.child := by
  obtain ⟨x,d,atHead,_,live,bs⟩ := observe (Bool.and_eq_true_iff.mp part6).1
  obtain ⟨a,b,_,rfl⟩ := step.outcome
  refine ⟨x,d,atHead,?_,bs,(retire_replace s a b).2.2.1⟩
  have eq := congrArg (Option.map (role n)) live
  rw [Option.map_map] at eq
  rw [State.child,show (grow s a b).gen = n+1 from congrArg Nat.succ inv.epoch]
  exact eq

theorem preserved {e s t n alloc} (law : R5 alloc) (ds : DisjointResults alloc)
    (v : L1.Valid e) (entryGen : e.gen = 0) (sep : Apart e)
    (prior : Visits alloc e n s) (step : Step alloc s t) :
    Carry s t ∧ Linked e t (n+1) ∧ Visits alloc e (n+1) t ∧
    s.cap < t.cap ∧ s.child ∈ past (n+1) ∧ t.child ∉ past (n+1) ∧
    (∀ x, CoversBound t.len t.cap x (marks (n+1)) ↔ x ≤ t.len) := by
  have pre := visits_reach prior
  have reach := L1.Reach.next pre step
  have inv := (finite_heads law ds v entryGen sep pre).1
  have next := (finite_heads law ds v entryGen sep reach).1
  have h := successor law (abstract_head inv) step
  refine ⟨carry law inv.toValid step,link reach next,covered law ds v entryGen sep reach,
    h.2.2.2,?_,?_,fun _ => cut_prefix (Nat.le_trans next.size next.bound)⟩
  · rw [State.child,inv.epoch,past]; exact List.mem_cons_self
  · rw [State.child,next.epoch]; exact current_live _

def Run (p : Packet) (alloc : Success) (e : State) (n : Nat) (r : Int) (t : State) :=
  accept p = true ∧ ∃ s, Visits alloc e n s ∧ ExitAt s r t

theorem correspondence {p alloc e n r t} (ok : accept p = true) (law : PhysicalR5 alloc)
    (ds : DisjointResults alloc) (v : L1.Valid e) (entryGen : e.gen = 0) (sep : Apart e) :
    Run p alloc e n r t ↔ L1.Returns alloc e n r t := by
  have r5 := project_r5 law
  constructor
  · rintro ⟨_,s,visits,done⟩
    have pre := visits_reach visits
    have inv := (finite_heads r5 ds v entryGen sep pre).1
    exact ⟨s,pre,(exit_iff inv.toValid).mp done⟩
  · rintro ⟨s,pre,done⟩
    have inv := (finite_heads r5 ds v entryGen sep pre).1
    exact ⟨ok,s,covered r5 ds v entryGen sep pre,(exit_iff inv.toValid).mpr done⟩

theorem sound {p alloc e n r t} (law : PhysicalR5 alloc) (ds : DisjointResults alloc)
    (v : L1.Valid e) (entryGen : e.gen = 0) (sep : Apart e) (run : Run p alloc e n r t) :
    p.cfg = graph ∧ Post e n r t ∧
    ∃ s, Linked e s n ∧ ExitAt s r t ∧ s.cap = e.cap * 2^n ∧
      s.frame = e.frame ∧ Apart s ∧ s.content = e.content := by
  have spec := (correspondence run.1 law ds v entryGen sep).mp run
  have post := (finite_return law ds v entryGen sep spec).1
  obtain ⟨ok,s,visits,stop⟩ := run
  have path := visits_reach visits
  obtain ⟨h,apart⟩ := finite_heads (project_r5 law) ds v entryGen sep path
  exact ⟨congrArg Packet.cfg (canonical ok),post,s,link path h,stop,(extent_exact path).1,
    h.stable,apart,h.kept⟩

end CRust.ResourceCFG.L1a
