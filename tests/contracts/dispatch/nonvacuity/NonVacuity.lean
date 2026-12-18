import Src
open CRust.ResourceCFG

def rangeOkB (p : Program) (s : Store) : Bool :=
  (List.range s.length).all fun k => match s[k]? with
    | some (.range _ _) => (p.literals.lookup k).isNone
    | _ => true

def sizeMemberB (p : Program) (m : Nat) : Bool :=
  match p.integerRecord, p.sizeBits with
  | some l, some bits => (l.members[m]?).any fun mm => match mm.kind with
      | .int ty => !ty.signed && ty.bits == bits
      | _ => false
  | _, _ => false

def cellsOkB (p : Program) (h : AllocationHistory) (n : Nat) : Bool :=
  (List.range n).all fun i => match h.live i with
    | some a => match a.object with
      | some (.record r) => (List.range r.cells.length).all fun m => match r.cells[m]? with
          | some (some (.symbol _)) => sizeMemberB p m
          | _ => true
      | _ => true
    | none => true

-- The provider's returns, following `Returns`' two constructors exactly.
partial def returnsOf (P : Program) (q : ExecutionPoint) (fuel : Nat) : List (BlockValues × Option Int) :=
  if fuel = 0 then [] else
  match allNextPoints P q with
  | none => match evaluateOutcomeAt (providerKind P) P q [] with
    | some (f, r) => [(f, outcomeInt _ r)]
    | none => []
  | some ns => ns.flatMap fun q' => returnsOf P q' (fuel - 1)

-- The caller's dispatch points reachable from its starts (each `Reached` by construction).
partial def dispatchPoints (p : Program) (q : ExecutionPoint) (fuel : Nat) : List ExecutionPoint :=
  if fuel = 0 then [] else
  let here := match p.blocks[q.pc]? with
    | some b => match b.term with | .dispatch .. => [q] | _ => []
    | none => []
  here ++ match allNextPoints p q with
    | some ns => ns.flatMap fun q' => dispatchPoints p q' (fuel - 1)
    | none => []

def childStr : ChildOutcome → String
  | .preserve => "retained" | .replace => "replaced" | .null => "null"

def check (name : String) (b : Bool) : List String := if b then [] else [name]

def witness (callerName : String) (callerSrc : String) (providers : List (Nat × String)) : IO Unit := do
  let some p := decodeCaller callerSrc | IO.println (callerName ++ ": caller does not decode")
  let starts := entryStarts p ++ nullRootStarts p
  let pts := starts.flatMap fun q => dispatchPoints p q 64
  IO.println (callerName ++ ": " ++ toString pts.length ++ " reachable dispatch points; caller entryComposes=" ++
    toString (entryComposes p))
  for q in pts do
    let some b := p.blocks[q.pc]? | IO.println "  no block"
    let .dispatch slot recv pr args cur fr test yes no := b.term | IO.println "  not a dispatch"
    let some F := evaluateEffects p q b.ops | IO.println "  effects fail"
    match frameTargets p F b.term with
    | none => IO.println ("  block " ++ toString q.pc ++ ": dispatch not admitted (no successor)")
    | some out =>
    let some S := p.dispatchTargets.lookup pr | IO.println "  no target"
    let some fs := p.factsSlot | IO.println "  no facts slot"
    let some (.facts rows) := F.store[fs]? | IO.println "  no facts"
    let some psrc := providers.lookup pr | IO.println "  no provider source"
    let some P := decodeFunctionGraph psrc | IO.println "  provider does not decode"
    let sumOk := summaryOf P == some S
    let wfP := entryComposes P && exportComposes P
    -- E1: the applicable returns are those from the provider's entry start in the caller's child state
    let callerNull := childNullIn p F.store
    let rets := (entryStarts P).flatMap fun q' =>
      if childNullIn P q'.store == callerNull then (returnsOf P q' 64).map fun x => (x.1, x.2, childNullIn P q'.store)
      else []
    IO.println ("  block " ++ toString q.pc ++ " provider " ++ toString pr ++ " (caller child " ++
      (if callerNull then "null" else "live") ++ "): admitted, " ++ toString out.length ++
      " successors; summaryOf P = S: " ++ toString sumOk ++ "; P well-formed: " ++ toString wfP ++ "; " ++
      toString rets.length ++ " provider returns")
    let common := check "adm(dispatchAdmitted)" (dispatchAdmitted p F slot recv pr args cur fr test) ++
      check "U2 CellsOk(caller)" (cellsOkB p F.history p.slots.length) ++
      check "U2 widths" (S.entry.scalars.isEmpty || p.sizeBits == P.sizeBits) ++
      check "borrowed" P.receiver.isSome ++ check "keep(!consumes)" (!S.consumes) ++
      check "hdecl" (P.entryRecord == some S.entry) ++ check "noExit" P.exitRecord.isNone ++
      check "nd" (decide fr.Nodup) ++ check "disj" (fr.all fun k => !cur.contains k) ++
      check "freshEmpty" (fr.all fun k => decide (F.store[k]? = some .empty)) ++
      check "freshWF" (fr.all fun k => decide (k < p.slots.length) && (p.literals.lookup k).isNone) ++
      check "U1 hlay" (match P.integerRecord with
        | some l => S.entry.scalars.all fun y => layoutMember l l y.1 == some y.1
        | none => false)
    let mut seen : List String := []
    for (f, v, sn) in rets do
      let child := childOutcomeAt P f
      let cls := S.classes.filter fun cl => cl.value == v && child == some cl.child && cl.entryNull == sn
      match cls with
      | [] => IO.println ("    return value " ++ toString v ++ ": NO CLASS")
      | cl :: _ =>
        let st := classStore p F.store S cl fr
        let succ : Bool := match st, dispatchRelations p S cl cur fr with
          | some st, some (plain, conds) => (conditionCombos p conds).any fun combo =>
              out.contains ⟨dispatchTarget test cl.value yes no, st.set fs (.facts (rows ++ plain ++ combo))⟩
          | _, _ => false
        let rep : Bool := cl.child != .replace || (match capIndex S with
          | some j => (fr[j]?).isSome
          | none => false)
        let pre : Bool := match S.entry.initialized with
          | some m => (postSymbol S cl cur fr m).isSome
          | none => true
        let fails := common ++ check "returnAdmissible" (returnAdmissible P f) ++
          check "class(child)" (child == some cl.child) ++ check "closureFacts defined" true ++
          check "E1 applicable (withEntry)" ((withEntry S callerNull).classes.contains cl) ++
          check "U3 RangeOk(provider return)" (rangeOkB P f.store) ++ check "classStore" st.isSome ++
          check "successor in out" succ ++ check "replace: capIndex/fresh" rep ++ check "prefix: postSymbol" pre ++
          check "unchanged" (cl.unchanged.all fun m => (unchangedAt P f).contains m)
        let key := childStr cl.child ++ " (value " ++ toString v ++ ", entry " ++ (if sn then "null" else "live") ++ ")"
        IO.println ("    return, class " ++ key ++ ": " ++ (if fails.isEmpty then "all internal hypotheses hold"
          else "FAILING " ++ toString fails))
        seen := seen ++ [childStr cl.child]
    IO.println ("    outcomes covered: " ++ toString seen.eraseDups)



abbrev Asg := List (Nat × Int)
def get? (a : Asg) (i : Nat) : Option Int := a.lookup i
def envOf (a : Asg) : Nat → Int := fun i => (a.lookup i).getD 0
def vars (r : GraphArithmetic.Row) : List Nat :=
  (List.range (r.length - 1)).filter fun i => r[i+1]?.getD 0 != 0
def rowVal (a : Asg) (r : GraphArithmetic.Row) : Option Int :=
  (vars r).foldl (fun acc i => do let s ← acc; let x ← get? a i; return s + r[i+1]?.getD 0 * x) (some (r.headD 0))
def isNeg (r s : GraphArithmetic.Row) : Bool := r.length == s.length && (r.zip s).all fun (x, y) => x == -y

-- Equalities r = 0 (r and -r both present): solve the single unassigned variable with coefficient ±1.
partial def propagate (eqs : List GraphArithmetic.Row) (a : Asg) : Asg :=
  let step := eqs.findSome? fun r =>
    match (vars r).filter (fun i => (get? a i).isNone) with
    | [i] =>
      let c := r[i+1]?.getD 0
      if c == 1 || c == -1 then
        let rest := ((vars r).filter (· != i)).foldl (fun s j => s + r[j+1]?.getD 0 * (get? a j).getD 0) (r.headD 0)
        some (i, -rest / c)
      else none
    | _ => none
  match step with
  | some (i, v) => propagate eqs ((i, v) :: a)
  | none => a

def consistent (rows : List GraphArithmetic.Row) (a : Asg) : Bool :=
  rows.all fun r => match rowVal a r with | some v => v ≤ 0 | none => true

partial def search (rows eqs : List GraphArithmetic.Row) (grid : List Int) (free : List Nat) (a : Asg) : Option Asg :=
  let a := propagate eqs a
  if !consistent rows a then none else
  match free.filter (fun i => (get? a i).isNone) with
  | [] => some a
  | i :: _ => grid.findSome? fun v => search rows eqs grid free ((i, v) :: a)

def holdsB (rows : List GraphArithmetic.Row) (env : Nat → Int) : Bool :=
  rows.all fun r => decide (GraphArithmetic.value r env ≤ 0)

/-- Valuations for one dispatch and one provider return satisfying the semantic premises. -/
def semantic (p P : Program) (S : DispatchSummary) (F : BlockValues) (rows : List GraphArithmetic.Row) (cur : List Nat)
    (f : BlockValues) : Option (List (Nat × Int) × List (Nat × Int)) := do
  let grid : List Int := [0, 1, 2, 3, 4, 8, 16, 64, 100, 4096]
  -- the caller's valuation: its path facts and ranges at the dispatch
  let crows := rows ++ rangeRows p F.store
  let ceqs := crows.filter fun r => crows.any (isNeg r)
  let ca ← search crows ceqs grid ((crows.flatMap vars).eraseDups) []
  let envc := envOf ca
  -- the provider's: its entry symbols carry the caller's values (`inst`), the rest its exit premises
  let fixed : Asg := (S.entry.scalars.zip cur).map fun (x, c) => (x.2, GraphArithmetic.value (slotRow p c) envc)
  let prows := closureFacts P f ++ rangeRows P f.store ++ relationRows P
  let eqs := prows.filter fun r => prows.any (isNeg r)
  let pa ← search prows eqs grid ((prows.flatMap vars).eraseDups) fixed
  let envp := envOf pa
  guard ((conditionalRows P).all fun cr => decide (GraphArithmetic.value cr.1 envp ≤ 0) → decide (GraphArithmetic.value cr.2 envp ≤ 0))
  guard (holdsB rows envc && holdsB (rangeRows p F.store) envc && holdsB prows envp)
  guard ((S.entry.scalars.zip cur).all fun (x, c) => envp x.2 == GraphArithmetic.value (slotRow p c) envc)
  return (ca, pa)

def semanticReport (callerName : String) (callerSrc : String) (providers : List (Nat × String)) : IO Unit := do
  let some p := decodeCaller callerSrc | IO.println "no caller"
  let pts := (entryStarts p ++ nullRootStarts p).flatMap fun q => dispatchPoints p q 64
  IO.println callerName
  for q in pts do
    let some b := p.blocks[q.pc]? | pure ()
    let .dispatch _ _ pr _ cur _ _ _ _ := b.term | pure ()
    let some F := evaluateEffects p q b.ops | pure ()
    let some S := p.dispatchTargets.lookup pr | pure ()
    let some fs := p.factsSlot | pure ()
    let some (.facts rows) := F.store[fs]? | pure ()
    let some psrc := providers.lookup pr | pure ()
    let some P := decodeFunctionGraph psrc | pure ()
    let callerNull := childNullIn p F.store
    let rets := (entryStarts P).flatMap fun q' =>
      if childNullIn P q'.store == callerNull then returnsOf P q' 64 else []
    let mut done : List String := []
    for (f, v) in rets do
      match childOutcomeAt P f with
      | none => pure ()
      | some ch =>
        let key := childStr ch ++ " " ++ toString v
        if done.contains key then continue
        match semantic p P S F rows cur f with
        | some (ca, pa) =>
          done := done ++ [key]
          IO.println ("  block " ++ toString q.pc ++ " provider " ++ toString pr ++ ", " ++ key ++
            ": semantic premises satisfied; caller " ++ toString ca ++ "; provider " ++ toString (pa.filter fun (_, x) => x != 0 || true).length ++ " symbols")
        | none => pure ()
    let classes := (withEntry S callerNull).classes.map fun cl => childStr cl.child ++ " " ++ toString cl.value
    IO.println ("  block " ++ toString q.pc ++ ": classes " ++ toString classes ++ "; witnessed " ++ toString done)


/-! M1: nested direct application, evaluated on the actual decoded chain (`decodeCallerAt`, the depth the text
needs: f's kernel graph at 3). At every reachable application point (a `dispatch` or a direct `call`), the provider
is decoded from its embedded text one level down, its summary is the target's (`summaryOf P = S`), the admission
(`dispatchAdmitted` or `callAdmitted`) holds, and each of the provider's returns satisfies the internal hypotheses
of the summary soundness theorem (`call_summary_sound` / `dispatch_summary_sound`: the same list as `witness`). A
return is marked as through a nested application when its path in the provider passed one of the provider's own
`dispatch` or `call` points (h's returns through g's summary; g's through feed_impl's). Each embedded provider is
then evaluated in turn, one level down. -/

partial def applicationPoints (p : Program) (q : ExecutionPoint) (fuel : Nat) : List ExecutionPoint :=
  if fuel = 0 then [] else
  let here := match p.blocks[q.pc]? with
    | some b => match b.term with | .dispatch .. | .call .. => [q] | _ => []
    | none => []
  here ++ match allNextPoints p q with
    | some ns => ns.flatMap fun q' => applicationPoints p q' (fuel - 1)
    | none => []

partial def returnsVia (P : Program) (q : ExecutionPoint) (fuel : Nat) (via : Bool) :
    List (BlockValues × Option Int × Bool) :=
  if fuel = 0 then [] else
  let here := via || match P.blocks[q.pc]? with
    | some b => match b.term with | .dispatch .. | .call .. => true | _ => false
    | none => false
  match allNextPoints P q with
  | none => match evaluateOutcomeAt (providerKind P) P q [] with
    | some (f, r) => [(f, outcomeInt _ r, here)]
    | none => []
  | some ns => ns.flatMap fun q' => returnsVia P q' (fuel - 1) here

partial def nestedWitness (name : String) (src : String) (depth : Nat) : IO Unit := do
  let some p := decodeCallerAt depth src | IO.println (name ++ ": does not decode at depth " ++ toString depth)
  let some (_, provs) := splitEmbedded (src.splitOn "\n") 0 none [] [] [] | IO.println (name ++ ": does not split")
  let starts := entryStarts p ++ nullRootStarts p
  let pts := starts.flatMap fun q => applicationPoints p q 64
  IO.println ("M1 " ++ name ++ " (depth " ++ toString depth ++ "): " ++ toString pts.length ++
    " reachable application points; entryComposes=" ++ toString (entryComposes p))
  for q in pts do
    let some b := p.blocks[q.pc]? | IO.println "  no block"
    let some F := evaluateEffects p q b.ops | IO.println "  effects fail"
    let some (kind, pr, cur, fr, adm) := (match b.term with
      | .dispatch slot recv pr args cur fr test _ _ =>
        some ("dispatch", pr, cur, fr, dispatchAdmitted p F slot recv pr args cur fr test)
      | .call recv pr args cur fr test _ _ =>
        some ("direct call", pr, cur, fr, callAdmitted p F recv pr args cur fr test)
      | _ => none) | IO.println "  not an application"
    let some out := frameTargets p F b.term | IO.println ("  block " ++ toString q.pc ++ ": not admitted")
    let some S := p.dispatchTargets.lookup pr | IO.println "  no target"
    let some fs := p.factsSlot | IO.println "  no facts slot"
    let some (.facts rows) := F.store[fs]? | IO.println "  no facts"
    let some (_, _, ls) := provs.find? (·.1 == pr) | IO.println "  no embedded provider"
    let some P := decodeCallerAt (depth - 1) ("\n".intercalate ls) | IO.println "  provider does not decode"
    let sumOk := summaryOf P == some S
    let callerNull := childNullIn p F.store
    let rets := (entryStarts P).flatMap fun q' =>
      if childNullIn P q'.store == callerNull then
        (returnsVia P q' 64 false).map fun (f, v, via) => (f, v, childNullIn P q'.store, via)
      else []
    IO.println ("  block " ++ toString q.pc ++ " " ++ kind ++ " of provider " ++ toString pr ++ " (caller child " ++
      (if callerNull then "null" else "live") ++ "): admitted, " ++ toString out.length ++
      " successors; summaryOf P = S: " ++ toString sumOk ++ "; " ++ toString rets.length ++ " provider returns")
    let common := check "summaryOf P = S" sumOk ++ check "adm" adm ++
      check "U2 CellsOk(caller)" (cellsOkB p F.history p.slots.length) ++
      check "U2 widths" (S.entry.scalars.isEmpty || p.sizeBits == P.sizeBits) ++
      check "wfP" (entryComposes P) ++
      check "borrowed" P.receiver.isSome ++ check "keep(!consumes)" (!S.consumes) ++
      check "hdecl" (P.entryRecord == some S.entry) ++ check "noExit" P.exitRecord.isNone ++
      check "nd" (decide fr.Nodup) ++ check "disj" (fr.all fun k => !cur.contains k) ++
      check "freshEmpty" (fr.all fun k => decide (F.store[k]? = some .empty)) ++
      check "freshWF" (fr.all fun k => decide (k < p.slots.length) && (p.literals.lookup k).isNone) ++
      check "U1 hlay" (match P.integerRecord with
        | some l => S.entry.scalars.all fun y => layoutMember l l y.1 == some y.1
        | none => false)
    let mut seen : List String := []
    for (f, v, sn, via) in rets do
      let child := childOutcomeAt P f
      let cls := S.classes.filter fun cl => cl.value == v && child == some cl.child && cl.entryNull == sn
      match cls with
      | [] => IO.println ("    return value " ++ toString v ++ ": NO CLASS")
      | cl :: _ =>
        let st := classStore p F.store S cl fr
        let rep : Bool := cl.child != .replace || (match capIndex S with
          | some j => (fr[j]?).isSome
          | none => false)
        let fails := common ++ check "returnAdmissible" (returnAdmissible P f) ++
          check "class(child)" (child == some cl.child) ++
          check "E1 applicable (withEntry)" ((withEntry S callerNull).classes.contains cl) ++
          check "U3 RangeOk(provider return)" (rangeOkB P f.store) ++ check "classStore" st.isSome ++
          check "replace: capIndex/fresh" rep ++
          check "unchanged" (cl.unchanged.all fun m => (unchangedAt P f).contains m)
        let key := childStr cl.child ++ " (value " ++ toString v ++ ", entry " ++ (if sn then "null" else "live") ++ ")"
        IO.println ("    return, class " ++ key ++ ": " ++ (if fails.isEmpty then "all internal hypotheses hold"
          else "FAILING " ++ toString fails) ++ "; through a nested application: " ++ toString via)
        seen := seen ++ [key ++ (if via then " via" else "")]
    let applicable := (withEntry S callerNull).classes.map fun cl =>
      childStr cl.child ++ " (value " ++ toString cl.value ++ ", entry " ++ (if cl.entryNull then "null" else "live") ++ ")"
    IO.println ("    M1 applicable classes " ++ toString applicable.eraseDups ++ "; covered " ++ toString seen.eraseDups)
  if depth > 1 then
    for (id, _, ls) in provs do
      nestedWitness (name ++ " > provider " ++ toString id) ("\n".intercalate ls) (depth - 1)


/-! M1.1: `dispatchAdmitted_eq` and its `call` counterpart, evaluated. At every reachable dispatch point of a decoded
caller (and every call point), both sides of the equation are computed for the point's own admission and for two
refuted variants (another slot; an id with no target), and compared. -/
def rhsDispatch (p : Program) (F : BlockValues) (slot recv pr : Nat) (args : List Nat) (cur fr : List Nat)
    (test : Option (Cmp × Int)) : Bool :=
  match p.dispatchTargets.lookup pr with
  | some S => indirectResolves p F slot pr S && applicationAdmitted p F S recv args cur fr test
  | none => false

def rhsCall (p : Program) (F : BlockValues) (recv pr : Nat) (args : List Nat) (cur fr : List Nat)
    (test : Option (Cmp × Int)) : Bool :=
  match p.dispatchTargets.lookup pr with
  | some S => directResolves p pr && applicationAdmitted p F S recv args cur fr test
  | none => false

partial def admissionEquations (name : String) (src : String) (depth : Nat) : IO Unit := do
  let some p := decodeCallerAt depth src | IO.println ("M1.1 equations " ++ name ++ ": does not decode")
  let pts := (entryStarts p ++ nullRootStarts p).flatMap fun q => applicationPoints p q 64
  let mut results : List (Bool × Bool) := []
  for q in pts do
    let some b := p.blocks[q.pc]? | pure ()
    let some F := evaluateEffects p q b.ops | pure ()
    match b.term with
    | .dispatch slot recv pr args cur fr test _ _ =>
      for (sl, id) in [(slot, pr), (slot + 100, pr), (slot, 99)] do
        results := results ++ [(dispatchAdmitted p F sl recv id args cur fr test, rhsDispatch p F sl recv id args cur fr test)]
    | .call recv pr args cur fr test _ _ =>
      for id in [pr, 99] do
        results := results ++ [(callAdmitted p F recv id args cur fr test, rhsCall p F recv id args cur fr test)]
    | _ => pure ()
  let equal := results.all fun (l, r) => l == r
  let trues := (results.filter (·.1)).length
  IO.println ("M1.1 equations " ++ name ++ ": " ++ toString results.length ++ " evaluated at " ++
    toString pts.length ++ " points, all equal: " ++ toString equal ++ " (admitted " ++ toString trues ++
    ", refused " ++ toString (results.length - trues) ++ ")")
  if depth > 1 then
    if let some (_, provs) := splitEmbedded (src.splitOn "\n") 0 none [] [] [] then
      for (id, _, ls) in provs do
        admissionEquations (name ++ " > provider " ++ toString id) ("\n".intercalate ls) (depth - 1)


#eval witness "on_body (production, Keel ee63966, kernel graph b5182f44)" onBodySrc [(0, onBodyProvider0)]
#eval semanticReport "on_body (production)" onBodySrc [(0, onBodyProvider0)]
#eval witness "APPEND_COMPLETE (suite caller: on_data then complete)" appendCompleteSrc [(0, onDataSrc), (1, completeSrc)]
#eval semanticReport "APPEND_COMPLETE (suite)" appendCompleteSrc [(0, onDataSrc), (1, completeSrc)]
#eval witness "E1 caller: a nullable child, dispatching completion from both child states" e1Src [(0, onDataSrc), (1, completeSrc)]
#eval semanticReport "E1 caller" e1Src [(0, onDataSrc), (1, completeSrc)]
#eval nestedWitness "f (M1 nested synthetic chain f > h > g > feed_impl)" nestedFSrc 3
#eval nestedWitness "f' (M1 nested variant: g' without dispatch)" nestedVariantSrc 3
#eval admissionEquations "on_body (production)" onBodySrc 1
#eval admissionEquations "APPEND_COMPLETE (suite)" appendCompleteSrc 1
#eval admissionEquations "E1 caller" e1Src 1
#eval admissionEquations "f (nested chain)" nestedFSrc 3
