import Provider
namespace CRust.ResourceCFG.Symbolic
open First AllocationHistory L1 GrowthReview
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- One local CFG for both range comparisons and acquisition, starting
-- after evaluation of the fresh request register. No fresh fuel.
def fragment := {ranges with blocks := [
  ⟨[.allocatorRequire 3 3],acquire⟩,
  ⟨[.move 2 1,capWrite],.edges [2]⟩,⟨[],.edges []⟩,
  ⟨[],.compare .gt (.value 7) (.const (maxSize/2)) 4 0⟩,
  ⟨[],.edges []⟩,⟨[],.compare .gt (.value 7) (.const 0) 3 4⟩]}
def atPC (q : ExecutionPoint) (pc visit : Nat) := {q with pc,visit}
theorem concreteEdges :
    allNextPoints fragment (atPC evaluated 5 0) =
      some [atPC pos 3 1,atPC (narrowed 0 0) 4 1] ∧
    allNextPoints fragment (atPC pos 3 1) =
      some [atPC high 4 2,atPC before 0 2] ∧
    allNextPoints fragment (atPC before 0 2) =
      some [atPC hold 1 3,atPC denied 2 3] := ⟨rfl,rfl,rfl⟩

-- The unmodified provider comparison with a facts slot records
-- the false edge as a row. Check that very row against a valuation.
def ceilingRow := rowSub (rowUnit p 6) (rowConst p (maxSize/2 : Nat))
theorem actualRow : ∃ yes, compareTargets p evaluated.store .gt (.value 7)
    (.const (maxSize/2)) 4 0 =
    some [yes,⟨0,evaluated.store.set 9 (.facts [ceilingRow])⟩] := by
  exact ⟨⟨4,evaluated.store.set 9 (.facts (compareRows p .gt (rowUnit p 6)
    (rowConst p (maxSize/2 : Nat))))⟩,rfl⟩
theorem rowMeaning (env : Nat → Int) : GraphArithmetic.value ceilingRow env ≤ 0 ↔
    env 6 ≤ ((maxSize/2 : Nat) : Int) := by
  unfold ceilingRow
  rw [value_rowSub env (by rfl),value_rowUnit env (by decide),value_rowConst]
  omega

theorem wrappingImpossible {l a c m : Nat} {env : Nat → Int}
    (branch : c < l+a) (wrap : 2^64 ≤ c*2) (allowed : l+a ≤ m)
    (bound : env 6 = (request c (l+a) m : Int)) :
    ¬ GraphArithmetic.Holds [ceilingRow] env := by
  intro holds
  have b := (rowMeaning env).mp (holds _ (by simp))
  have bad := wrapFails wrap branch allowed
  omega

-- All members except the owned projection and capacity keep their
-- recorded contents. The root keeps its incoming identity. The
-- caller input, descriptor, facts and out-of-footprint slots agree.
theorem frameExact :
    (sealedH.live 0).map LiveAllocation.identity = some (.incoming 0) ∧
    (∀ i, i ≠ 1 → movedS[i]? = before.store[i]?) ∧
    (∀ j, j ≠ 2 → (cells 6).cells[j]? = (cells 5).cells[j]?) ∧
    (∀ i, i ≠ 0 → i ≠ 1 → sealedH.live i = emptyH.live i ∧
      sealedH.installed i = emptyH.installed i ∧ sealedH.related i = emptyH.related i) := by
  refine ⟨rfl,?_,(unchanged 16).2.2.2,?_⟩
  · intro i ne
    change (before.store.set 1 liveB)[i]? = _
    exact List.getElem?_set_ne (Ne.symm ne)
  · intro i h k
    cases i with
    | zero => contradiction
    | succ i => cases i with
      | zero => contradiction
      | succ i => exact ⟨rfl,rfl,rfl⟩

-- An exact semantic binding, not merely membership of the interval.
def Binds (env : Nat → Int) (a m d : Nat) :=
  env 4 = 0 ∧ env 5 = 0 ∧ env 10 = a ∧ env 6 = d ∧
  env 6 = (request 0 a m : Int) ∧ GraphArithmetic.Holds [ceilingRow] env ∧
  GraphArithmetic.value (symbolRow p 6) env = d ∧ denotes finished d

theorem covers {a m d : Nat} (go : plan 0 a 0 m = .allocate d)
    (env : Nat → Int) (l : env 4 = 0) (k : env 5 = 0) (actual : env 10 = a) :
    let env' := fun i => if i = 6 then (d : Int) else env i
    Binds env' a m d ∧ (∀ i, i ≠ 6 → env' i = env i) ∧
    contains absent.store 10 a ∧ contains evaluated.store 6 d ∧ contains pos.store 6 d ∧
    contains before.store 6 d ∧ allNextPoints fragment (atPC before 0 2) =
      some [atPC hold 1 3,atPC denied 2 3] ∧ Completes hold [put,cap] finished := by
  have reach := (reachIff ..).mpr go
  obtain ⟨_,hi,_,_,_,den,_⟩ := integrated reach
  obtain ⟨x,_,_,_,eq⟩ := (allocateIff ..).mp go
  simp only [Nat.zero_add,Nat.sub_zero] at x eq
  have positive := (firstComplete go).1
  have le : d ≤ maxSize := by omega
  dsimp only
  refine ⟨⟨l,k,actual,rfl,?_,?_,?_,den⟩,?_,⟨0,maxSize,rfl,by omega,x⟩,
    (fit ..).mpr ⟨by omega,le⟩,(fit ..).mpr ⟨positive,le⟩,
    (fit ..).mpr ⟨positive,hi⟩,concreteEdges.2.2,complete⟩
  · exact congrArg Int.ofNat eq.symm
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    rw [rowMeaning]
    simp [hi]
  · change GraphArithmetic.value (rowUnit p 6) _ = _
    rw [value_rowUnit _ (by decide)]
    rfl
  · intro i ne; simp [ne]

theorem coupled {c o x f v a d}
    (call : W2 w2 c o x (pointFrame nullAt) f v)
    (go : plan 0 a 0 v.z.toNat = .allocate d) :
    f = pointFrame nullAt ∧ v = ⟨Components.word,limit x⟩ ∧
    Reach 0 a 0 (limit x) d ∧ denotes finished d ∧
    sole issued 2 ∧ sole sealedH 1 ∧ denied.history = nullAt.history := by
  have u := readerApplies call.arg call.caller (pointFrame nullAt)
  have e := call.run.symm.trans u.run
  simp only [Option.some.injEq,Prod.mk.injEq] at e
  rw [e.2.2] at go
  have h : Reach 0 a 0 (limit x) d := (reachIff ..).mpr go
  exact ⟨e.1,e.2.2,h,(integrated h).2.2.2.2.2.1,linear.1,linear.2.2.2,rfl⟩

theorem counterSize {env : Nat → Int} : ¬ Binds env 1 16 15 := by
  intro h
  have eq := h.2.2.2.1.symm.trans h.2.2.2.2.1
  exact (by decide : (15 : Int) ≠ (request 0 1 16 : Int)) eq
end CRust.ResourceCFG.Symbolic
