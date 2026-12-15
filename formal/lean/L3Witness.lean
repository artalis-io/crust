import ResourceCFG
namespace CRust.ResourceCFG
namespace L3Witness

/-! Non-vacuity of `dispatch_replace_extent` (kernel-checked; no `native_decide`). A borrowed provider (decoded from
a graph by the model's decoder, printed as a term) at an admitted return whose child is a replacement: the
replacement's captured extent key is an extent literal (16), exercising U3's literal case. Every hypothesis is
established by kernel evaluation; the theorem then yields the caller's fresh extent symbol's lower bound. -/

def wP : Program :=
{ slots := [CRust.ResourceCFG.Kind.allocator, CRust.ResourceCFG.Kind.owner, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.owner, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.extent, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.facts, CRust.ResourceCFG.Kind.loan, CRust.ResourceCFG.Kind.extent, CRust.ResourceCFG.Kind.extent, CRust.ResourceCFG.Kind.owner], shape := some { parent := 1, allocator := some 0, children := [3] }, blocks := [{ ops := [], term := CRust.ResourceCFG.Term.resizeChild 3 13 0 12 7 1 2 }, { ops := [], term := CRust.ResourceCFG.Term.ret (CRust.ResourceCFG.Exit.scalar (CRust.ResourceCFG.CInt.Expr.literal { signed := true, bits := 32, rank := 3 } 1)) }, { ops := [], term := CRust.ResourceCFG.Term.ret (CRust.ResourceCFG.Exit.scalar (CRust.ResourceCFG.CInt.Expr.literal { signed := true, bits := 32, rank := 3 } 0)) }], localStorage := false, intent := CRust.ResourceCFG.Intent.drop, relations := [], sizeBits := some 64, literals := [(2, 72), (6, 16)], initializedThrough := [], resizeSizes := [], viewIndices := [], metadataResults := [], prefixes := [], windows := [], projection := none, firstMember := none, scalarHeader := [], scalarBranches := [], scalarRequests := [], scalarCreations := [], ownedProjections := [({ record := 0, member := 1 }, 3)], consumedChildren := [], boundChild := none, voidEntries := [], localEntries := [], integerRecord := some { declaration := 0, bytes := 72, alignment := 8, pointerBits := 64, members := [{ offset := 16, alignment := 8, kind := CRust.ResourceCFG.MemberKind.descriptor }, { offset := 24, alignment := 8, kind := CRust.ResourceCFG.MemberKind.owned }, { offset := 32, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 40, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 48, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 56, alignment := 4, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 32, rank := 3 } }, { offset := 64, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := true, bits := 64, rank := 4 } }] }, allocatorAlignments := [], allocatorInstances := [0], sharedFormal := none, scalarSignature := some { parameters := [], result := { signed := true, bits := 32, rank := 3 } }, voidResult := false, entryRecord := some { root := 1, inst := 0, key := 2, alignment := 8, descriptor := none, child := some { slot := 3, cap := 3, nullable := false }, scalars := [(3, 5)], relations := [], exitRelations := [], initialized := none, prefixPreserved := false }, borrowShape := true, receiver := some (CRust.ResourceCFG.ReceiverMode.exclusive), providerInputs := [], factsSlot := some 9, inputValues := [], sourceRegions := [], sourceDisjoint := [], sourceUnshared := [], interfaceTable := none, entryInterface := none, pointerResult := false, tokens := [], ownedExtents := [], exitRecord := none, designators := [], dispatchTargets := [], entryRootNullable := false }

def wE : EntryRecord := { root := 1, inst := 0, key := 2, alignment := 8, descriptor := none, child := some { slot := 3, cap := 3, nullable := false }, scalars := [(3, 5)], relations := [], exitRelations := [], initialized := none, prefixPreserved := false }
def wL : IntegerRecordLayout := { declaration := 0, bytes := 72, alignment := 8, pointerBits := 64, members := [{ offset := 16, alignment := 8, kind := CRust.ResourceCFG.MemberKind.descriptor }, { offset := 24, alignment := 8, kind := CRust.ResourceCFG.MemberKind.owned }, { offset := 32, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 40, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 48, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 56, alignment := 4, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 32, rank := 3 } }, { offset := 64, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := true, bits := 64, rank := 4 } }] }
def wS : DispatchSummary := summarize wE wL wP []

-- The replaced child's captured extent is symbol 6, the literal 16; the cap cell holds it.
def wCells : List (Option CellValue) := [none, none, none, some (.symbol 6), none, none, none]
def wRoot : LiveAllocation := ⟨.incoming 1, some (.record ⟨0, wCells⟩), some ⟨0, 72, some 8⟩⟩
def wChild : LiveAllocation := ⟨.created 0, none, none⟩
def wHistory : AllocationHistory :=
  ⟨1, 0, fun i => if i = 1 then some wRoot else if i = 3 then some wChild else none,
   fun i => if i = 3 then some (.incoming 1, ⟨0, 1⟩, .created 0) else none,
   fun i => if i = 3 then some (.incoming 1, 3) else none, none, fun _ => none⟩
def wStore : Store :=
  [.empty, .bytes (some 0) 2 0, .empty, .bytes (some 0) 6 0, .empty, .range 0 (2 ^ 64 - 1), .empty, .empty, .empty,
   .facts [], .empty, .empty, .empty, .empty]
def wF : BlockValues := ⟨wStore, wHistory, [], 0, 0, 1, 0⟩

theorem rangeOk_of_check {p : Program} {s : Store}
    (h : (s.zipIdx.all fun (x : Binding × Nat) => match x.1 with
      | .range _ _ => (p.literals.lookup x.2).isNone
      | _ => true) = true) : RangeOk p s := by
  intro k lo hi hk
  have mem : (Binding.range lo hi, k) ∈ s.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hk
  have := List.all_eq_true.mp h _ mem
  simpa [Option.isNone_iff_eq_none] using this

theorem holds_of_check {ctx : GraphArithmetic.Context} {env : Nat → Int}
    (h : (ctx.all fun r => decide (GraphArithmetic.value r env ≤ 0)) = true) : GraphArithmetic.Holds ctx env := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem premises_of {p : Program} {s : Store} {env : Nat → Int}
    (h : ((rangeRows p s ++ relationRows p).all fun r => decide (GraphArithmetic.value r env ≤ 0)) = true)
    (hc : conditionalRows p = []) : ExitPremises p s [] env := by
  refine ⟨holds_of_check (by simpa using h), ?_⟩
  intro cr hcr; rw [hc] at hcr; cases hcr

theorem w_entry : wP.entryRecord = some wS.entry := by decide
theorem w_child : wS.entry.child = some ⟨3, 3, false⟩ := by decide
theorem w_admissible : returnAdmissible wP wF = true := by decide
theorem w_replace : childOutcomeAt wP wF = some .replace := by decide
theorem w_cap : capIndex wS = some 0 := by decide
theorem w_rangeOk : RangeOk wP wF.store := rangeOk_of_check (by decide)
theorem w_facts : closureFacts wP wF = [] := by decide
theorem w_premises : ExitPremises wP wF.store [] (fun _ => 0) := by
  refine ⟨holds_of_check (by decide), ?_⟩
  have : conditionalRows wP = [] := by decide
  intro cr hcr; rw [this] at hcr; cases hcr

/-- The corrected replacement-extent theorem applies to this admitted replacement outcome. -/
theorem w_replace_extent : 1 ≤ postEnv (fun _ => 0) [10] (postVals wP wS wF (fun _ => 0)) 10 :=
  dispatch_replace_extent w_entry w_child w_admissible w_replace w_cap (by decide) (by decide) w_rangeOk w_facts
    w_premises

/-- And the bound is not trivially met: the fresh symbol carries the replacement's extent, 16. -/
theorem w_value : postEnv (fun _ => 0) [10] (postVals wP wS wF (fun _ => 0)) 10 = 16 := by decide


/-! Non-vacuity of `dispatch_ranges_sound` (whole-store ranges, Gap D) for each outcome: retained, replaced, null.
The caller is the same record program (its child live, or nullable for the null outcome); its fresh symbol is
slot 10, unbound before the call. -/

def wPn : Program :=
{ slots := [CRust.ResourceCFG.Kind.allocator, CRust.ResourceCFG.Kind.owner, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.owner, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.extent, CRust.ResourceCFG.Kind.symbol, CRust.ResourceCFG.Kind.facts, CRust.ResourceCFG.Kind.loan, CRust.ResourceCFG.Kind.extent, CRust.ResourceCFG.Kind.extent, CRust.ResourceCFG.Kind.owner], shape := some { parent := 1, allocator := some 0, children := [3] }, blocks := [{ ops := [], term := CRust.ResourceCFG.Term.resizeChild 3 13 0 12 7 1 2 }, { ops := [], term := CRust.ResourceCFG.Term.ret (CRust.ResourceCFG.Exit.scalar (CRust.ResourceCFG.CInt.Expr.literal { signed := true, bits := 32, rank := 3 } 1)) }, { ops := [], term := CRust.ResourceCFG.Term.ret (CRust.ResourceCFG.Exit.scalar (CRust.ResourceCFG.CInt.Expr.literal { signed := true, bits := 32, rank := 3 } 0)) }], localStorage := false, intent := CRust.ResourceCFG.Intent.drop, relations := [], sizeBits := some 64, literals := [(2, 72), (6, 16)], initializedThrough := [], resizeSizes := [], viewIndices := [], metadataResults := [], prefixes := [], windows := [], projection := none, firstMember := none, scalarHeader := [], scalarBranches := [], scalarRequests := [], scalarCreations := [], ownedProjections := [({ record := 0, member := 1 }, 3)], consumedChildren := [], boundChild := none, voidEntries := [], localEntries := [], integerRecord := some { declaration := 0, bytes := 72, alignment := 8, pointerBits := 64, members := [{ offset := 16, alignment := 8, kind := CRust.ResourceCFG.MemberKind.descriptor }, { offset := 24, alignment := 8, kind := CRust.ResourceCFG.MemberKind.owned }, { offset := 32, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 40, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 48, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 64, rank := 4 } }, { offset := 56, alignment := 4, kind := CRust.ResourceCFG.MemberKind.int { signed := false, bits := 32, rank := 3 } }, { offset := 64, alignment := 8, kind := CRust.ResourceCFG.MemberKind.int { signed := true, bits := 64, rank := 4 } }] }, allocatorAlignments := [], allocatorInstances := [0], sharedFormal := none, scalarSignature := some { parameters := [], result := { signed := true, bits := 32, rank := 3 } }, voidResult := false, entryRecord := some { root := 1, inst := 0, key := 2, alignment := 8, descriptor := none, child := some { slot := 3, cap := 3, nullable := true }, scalars := [(3, 5)], relations := [], exitRelations := [], initialized := none, prefixPreserved := false }, borrowShape := true, receiver := some (CRust.ResourceCFG.ReceiverMode.exclusive), providerInputs := [], factsSlot := some 9, inputValues := [], sourceRegions := [], sourceDisjoint := [], sourceUnshared := [], interfaceTable := none, entryInterface := none, pointerResult := false, tokens := [], ownedExtents := [], exitRecord := none, designators := [], dispatchTargets := [], entryRootNullable := false }
def wEn : EntryRecord := { root := 1, inst := 0, key := 2, alignment := 8, descriptor := none, child := some { slot := 3, cap := 3, nullable := true }, scalars := [(3, 5)], relations := [], exitRelations := [], initialized := none, prefixPreserved := false }
def wSn : DispatchSummary := summarize wEn wL wPn []

def wCallerStore : Store :=
  [.empty, .bytes (some 0) 2 0, .empty, .owner (some 0), .empty, .range 0 (2 ^ 64 - 1), .empty, .empty, .empty,
   .facts [], .empty, .empty, .empty, .empty]

-- Retained: the child keeps its entry lifetime; the cap cell holds the literal 16.
def wHistoryKept : AllocationHistory :=
  ⟨0, 0, fun i => if i = 1 then some wRoot else if i = 3 then some ⟨.incoming 3, none, none⟩ else none,
   fun i => if i = 3 then some (.incoming 1, ⟨0, 1⟩, .incoming 3) else none,
   fun i => if i = 3 then some (.incoming 1, 3) else none, none, fun _ => none⟩
def wFKept : BlockValues :=
  ⟨[.empty, .bytes (some 0) 2 0, .empty, .owner (some 0), .empty, .range 0 (2 ^ 64 - 1), .empty, .empty, .empty,
    .facts [], .empty, .empty, .empty, .empty], wHistoryKept, [], 0, 0, 1, 0⟩
-- Null: the provider ended the child.
def wHistoryNull : AllocationHistory :=
  ⟨0, 0, fun i => if i = 1 then some wRoot else none, fun _ => none, fun _ => none, none, fun _ => none⟩
def wFNull : BlockValues :=
  ⟨[.empty, .bytes (some 0) 2 0, .empty, .null, .empty, .range 0 (2 ^ 64 - 1), .empty, .empty, .empty,
    .facts [], .empty, .empty, .empty, .empty], wHistoryNull, [], 0, 0, 1, 0⟩

def clKept : OutcomeClass := ⟨some 1, .preserve, [], false⟩
def clRep : OutcomeClass := ⟨some 1, .replace, [], false⟩
def clNull : OutcomeClass := ⟨some 1, .null, [], true⟩

def st_retained : Store := (classStore wP wCallerStore wS clKept [10]).getD []

theorem w_ranges_retained :
    classStore wP wCallerStore wS clKept [10] = some st_retained ∧
      GraphArithmetic.Holds (rangeRows wP st_retained) (postEnv (fun _ => 0) [10] (postVals wP wS wFKept (fun _ => 0))) :=
  have hst : classStore wP wCallerStore wS clKept [10] = some st_retained := by decide
  ⟨hst, dispatch_ranges_sound (P := wP) (f := wFKept) (envc := fun _ => 0) (envp := fun _ => 0) (rowsF := [])
    (l := wL) (e := wE)
    (hs := hst) (he := by decide) (keep := by decide) (nd := by decide) (freshEmpty := by decide)
    (freshWF := by decide) (rangesC := holds_of_check (by decide)) (hdecl := by decide) (noExit := by decide)
    (hint := by decide) (hlay := by decide) (adm := by decide) (child := by decide) (hf := by decide)
    (hp := (premises_of (by decide) (by decide)))
    (bitsEq := fun _ => by decide) (rangeOk := rangeOk_of_check (by decide))⟩

def st_replaced : Store := (classStore wP wCallerStore wS clRep [10]).getD []

theorem w_ranges_replaced :
    classStore wP wCallerStore wS clRep [10] = some st_replaced ∧
      GraphArithmetic.Holds (rangeRows wP st_replaced) (postEnv (fun _ => 0) [10] (postVals wP wS wF (fun _ => 0))) :=
  have hst : classStore wP wCallerStore wS clRep [10] = some st_replaced := by decide
  ⟨hst, dispatch_ranges_sound (P := wP) (f := wF) (envc := fun _ => 0) (envp := fun _ => 0) (rowsF := [])
    (l := wL) (e := wE)
    (hs := hst) (he := by decide) (keep := by decide) (nd := by decide) (freshEmpty := by decide)
    (freshWF := by decide) (rangesC := holds_of_check (by decide)) (hdecl := by decide) (noExit := by decide)
    (hint := by decide) (hlay := by decide) (adm := w_admissible) (child := w_replace) (hf := w_facts)
    (hp := w_premises)
    (bitsEq := fun _ => by decide) (rangeOk := w_rangeOk)⟩

def st_null : Store := (classStore wPn wCallerStore wSn clNull [10]).getD []

theorem w_ranges_null :
    classStore wPn wCallerStore wSn clNull [10] = some st_null ∧
      GraphArithmetic.Holds (rangeRows wPn st_null) (postEnv (fun _ => 0) [10] (postVals wPn wSn wFNull (fun _ => 0))) :=
  have hst : classStore wPn wCallerStore wSn clNull [10] = some st_null := by decide
  ⟨hst, dispatch_ranges_sound (P := wPn) (f := wFNull) (envc := fun _ => 0) (envp := fun _ => 0) (rowsF := [])
    (l := wL) (e := wEn)
    (hs := hst) (he := by decide) (keep := by decide) (nd := by decide) (freshEmpty := by decide)
    (freshWF := by decide) (rangesC := holds_of_check (by decide)) (hdecl := by decide) (noExit := by decide)
    (hint := by decide) (hlay := by decide) (adm := by decide) (child := by decide) (hf := by decide)
    (hp := (premises_of (by decide) (by decide)))
    (bitsEq := fun _ => by decide) (rangeOk := rangeOk_of_check (by decide))⟩

/-- The three classes' successor stores differ as the outcomes say: the replaced child carries the fresh extent
symbol, the retained child its lifetime, the null child is null. -/
theorem w_child_bindings :
    ((classStore wP wCallerStore wS clRep [10]).bind (·[3]?)) = some (.bytes (some 0) 10 0) ∧
    ((classStore wP wCallerStore wS clKept [10]).bind (·[3]?)) = some (.owner (some 0)) ∧
    ((classStore wPn wCallerStore wSn clNull [10]).bind (·[3]?)) = some .null := by decide

/-! E1 non-vacuity (kernel-checked): entry-conditioned applicability. A summary with a class from the live entry
state (retained) and one from the null entry state (null): a caller whose child is live gets exactly the retained
class, one whose child is null exactly the null class, and the caller states are read from the stores used above. -/

def wSE : DispatchSummary := {wS with classes := [clKept, clNull]}

theorem w_entry_live : (withEntry wSE (childNullIn wP wCallerStore)).classes = [clKept] := by decide
theorem w_entry_null :
    (withEntry wSE (childNullIn wPn [.empty, .bytes (some 0) 2 0, .empty, .null, .empty, .range 0 (2 ^ 64 - 1),
      .empty, .empty, .empty, .facts [], .empty, .empty, .empty, .empty])).classes = [clNull] := by decide
-- the filter keeps every class of the caller's state (`mem_withEntry`), on both states
theorem w_entry_keeps : clKept ∈ (withEntry wSE false).classes ∧ clNull ∈ (withEntry wSE true).classes :=
  ⟨mem_withEntry (by decide) rfl, mem_withEntry (by decide) rfl⟩

/-! E2 non-vacuity (kernel-checked): S4's checked footprints (the receipt's `member_writes`, as both checkers
report them for Keel ee63966's configured KlHttpConn): `body_cut` at [4264, 4268) and `body_error_status` at
[4268, 4272) are written; the path member `req.body_reader` at [2712, 2720) loads the same bytes afterwards. The
control: a write overlapping the path member's first byte changes its load (the test is not vacuous). -/

open MemberWrites in
theorem w_e2_s4 (m : MemberWrites.Store) (v1 v2 : Nat → Nat) :
    load (storeAll m [(4264, 4, v1), (4268, 4, v2)]) 2712 8 = load m 2712 8 :=
  load_storeAll_disjoint m 2712 8 _ (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl)

open MemberWrites in
theorem w_e2_overlap : disjointRanges 2712 4 2712 8 = false ∧
    load (store (fun _ => 0) 2712 4 (fun _ => 1)) 2712 8 ≠ load (fun _ => 0) 2712 8 := by decide

end L3Witness
end CRust.ResourceCFG
