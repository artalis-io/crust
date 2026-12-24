import L1Store
namespace CRust.ResourceCFG.L1Accept
open L1 L1a L1Store
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

-- One total decoding, including the source projection and cut certificate.
def wire : String := "l1 1 direct exclusive u64 rank4 i32 root344 align8\nrequires live root writable stable allocator descriptor ops ctx unique child positive extent cap\nrequires len <= initialized <= cap R5 same allocator replacement fresh NULL unchanged\nrequires source live initialized count stable disjoint full root and all child lifetimes no interference\nensures 0 length len+count content original++source initialized length cap monotone\nensures -1 length len content original cap monotone current live child no rollback\nlayout 0:alloc 16:child 24:len 32:cap width8\n0 load len cap checked remaining MAX-len count>remaining 6 1\n1 checked end len+count end>cap 2 5\n2 cap>MAX/2 6 3\n3 checked double cap resize_child 1 2 3 6 7 4 6\n4 install 2 1 store cap 17 retire current fresh next transfer prefix min(len,double) R5 original\ncut 4 1 carry 4 8 rename 17 5 clear 7 15 16 17 reset facts no loans preserve frame\n5 copy_bytes child len count end source exact concat store len end return 0\n6 return -1 current\n"

def accept (input : String) := input == wire && ready && L1a.accept packet

theorem accepts : accept wire = true := by simp [accept,checked,L1a.accepts]

theorem decode {input} (ok : accept input = true) :
    input = wire ∧ ready = true ∧ L1a.accept packet = true := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

-- A relational content certificate. There is no information above the
-- logical prefix. A failed operation retains the current view.
inductive Slice where
  | original
  | appended
  deriving DecidableEq

def bytes (e : State) : Slice → Bytes
  | .original => e.content
  | .appended => e.content ++ e.frame.src

def result (r : Int) := if r = 0 then Slice.appended else .original

-- Full root footprint in the configured program, including opaque storage.
structure Loan (e : State) (n base : Nat) (read : Nat → Option Bytes) (src : Bytes) : Prop where
  initialized : e.frame.readable ≤ src.length
  actual : src.take e.frame.src.length = e.frame.src
  separate : e.frame.srcBase + e.frame.src.length ≤ base ∨ base + 344 ≤ e.frame.srcBase
  stable : ∀ i ≤ n, read i = some src

theorem project {e n base read src} (l : Loan e n base read src) :
    SourceLoan e n base read src := by
  refine ⟨l.initialized,l.actual,?_,l.stable⟩
  have := l.separate
  omega

theorem rebind {input alloc e n s t} (ok : accept input = true)
    (law : PhysicalR5 alloc) (ds : DisjointResults alloc) (v : L1.Valid e)
    (g : e.gen = 0) (sep : Apart e) (prior : Visits alloc e n s) (step : Step alloc s t) :
    ∃ x y, successful = some x ∧ cut = some y ∧
    exactPoint true x = true ∧ exactPoint false y = true ∧
    (x.history.live 1).map (fun c => role n c.identity) = some t.child ∧
    (y.history.live 1).map (fun c => role (n+1) c.identity) = some t.child ∧
    Carry s t ∧ Linked e t (n+1) ∧ Visits alloc e (n+1) t ∧
    s.child ∈ past (n+1) ∧ t.child ∉ past (n+1) ∧ t.frame = e.frame ∧
    t.cap > s.cap ∧ t.content = bytes e .original ∧ Seen t [1] := by
  obtain ⟨_,stores,h⟩ := decode ok
  obtain ⟨_,_,_,⟨x,hx,_,a⟩,⟨y,hy,_,b⟩,post⟩ := reopen h law ds v g sep prior step
  rw [ready,hx,hy] at stores
  exact ⟨x,y,hx,hy,(Bool.and_eq_true_iff.mp stores).2,(Bool.and_eq_true_iff.mp stores).1,a,b,post⟩

theorem sound {input alloc e n r t base read src} (ok : accept input = true)
    (law : PhysicalR5 alloc) (ds : DisjointResults alloc) (v : L1.Valid e)
    (g : e.gen = 0) (sep : Apart e) (loan : Loan e n base read src)
    (trace : L1.Returns alloc e n r t) :
    Run packet alloc e n r t ∧ Post e n r t ∧ t.content = bytes e (result r) ∧
    read n = some src ∧ t.child ∉ past n := by
  have run := (correspondence (decode ok).2.2 law ds v g sep).mpr trace
  have post := (L1a.sound law ds v g sep run).2.1
  refine ⟨run,post,?_,(project loan).stable n (Nat.le_refl n),?_⟩
  · rcases post.result with h|h
    · simp [result,h.1,bytes,h.2.2]
    · simp [result,h.1,bytes,h.2.2.1]
  · exact post.unique


-- Every concrete history is covered by repeated, completely checked
-- boundaries. A rejected addition may leave before the first head.
inductive CheckedPath (alloc : Success) (e : State) : Nat → State → Prop
  | start : Linked e e 0 → CheckedPath alloc e 0 e
  | next {n s t x y} : CheckedPath alloc e n s → Step alloc s t →
      successful = some x → cut = some y →
      exactPoint true x = true → exactPoint false y = true →
      (x.history.live 1).map (fun c => role n c.identity) = some t.child →
      (y.history.live 1).map (fun c => role (n+1) c.identity) = some t.child →
      Carry s t → Linked e t (n+1) → Seen t [1] →
      s.child ∈ past (n+1) → t.child ∉ past (n+1) → CheckedPath alloc e (n+1) t

theorem finite {input alloc e n s} (ok : accept input = true)
    (law : PhysicalR5 alloc) (ds : DisjointResults alloc) (v : L1.Valid e)
    (g : e.gen = 0) (sep : Apart e) (path : L1.Reach alloc e n s) :
    CheckedPath alloc e n s := by
  induction path with
  | start => exact .start (link (alloc:=alloc) .start (establish v g))
  | next pre step ih =>
    obtain ⟨_,_,a,b,c,d,i,j,h,k,_,old,fresh,_,_,_,seen⟩ :=
      rebind ok law ds v g sep (L1a.covered (project_r5 law) ds v g sep pre) step
    exact .next ih step a b c d i j h k seen old fresh

theorem integrated {input alloc e n r t base read src} (ok : accept input = true)
    (law : PhysicalR5 alloc) (ds : DisjointResults alloc) (v : L1.Valid e)
    (g : e.gen = 0) (sep : Apart e) (loan : Loan e n base read src)
    (trace : L1.Returns alloc e n r t) :
    Post e n r t ∧ t.content = bytes e (result r) ∧ read n = some src ∧
    ∃ s, CheckedPath alloc e n s ∧ ExitAt s r t ∧
      s.cap = e.cap * 2^n ∧ s.frame = e.frame ∧ Apart s ∧ s.content = e.content := by
  obtain ⟨run,post,content,live,_⟩ := sound ok law ds v g sep loan trace
  obtain ⟨_,s,visits,done⟩ := run
  have path := visits_reach visits
  obtain ⟨inv,apart⟩ := finite_heads (project_r5 law) ds v g sep path
  exact ⟨post,content,live,s,finite ok law ds v g sep path,done,(extent_exact path).1,
    inv.stable,apart,inv.kept⟩

theorem example_run {src n r t} (small : List.length src ≤ 3)
    (trace : L1.Returns sameAddress (ex src) n r t) :
    accept wire = true ∧ Run packet sameAddress (ex src) n r t ∧
    Post (ex src) n r t ∧ t.content = bytes (ex src) (result r) ∧
    ∃ s, CheckedPath sameAddress (ex src) n s ∧ ExitAt s r t := by
  have loan : Loan (ex src) n 512 (fun _ => some src) src := by
    refine ⟨Nat.le_refl _,by simp [ex],Or.inl ?_,fun _ _ => rfl⟩
    simp [ex]; omega
  have sep : Apart (ex src) := Or.inl (by simp [ex]; omega)
  obtain ⟨a,b,c,_⟩ := sound accepts example_r5 example_disjoint (ex_valid _ small) rfl sep loan trace
  obtain ⟨_,_,_,s,path,done,_⟩ :=
    integrated accepts example_r5 example_disjoint (ex_valid _ small) rfl sep loan trace
  exact ⟨accepts,a,b,c,s,path,done⟩

theorem witnesses :
    accept wire = true ∧ Run packet sameAddress (ex []) 0 0 (finish (ex [])) ∧
    Run packet sameAddress (ex [10]) 1 0 (finish (grow (ex [10]) 100 [42])) ∧
    Run packet sameAddress s0 2 0 (finish s2) ∧ Run packet sameAddress s0 1 (-1) s1 ∧
    s1.address = s0.address ∧ s1.child ≠ s0.child :=
  ⟨accepts,(example_run (by decide) zero.1).2.1,(example_run (by decide) one.1).2.1,
    (example_run (by decide) multiple.1).2.1,(example_run (by decide) fail_after_growth.1).2.1,
    no_rollback.1,no_rollback.2.1⟩

end CRust.ResourceCFG.L1Accept
