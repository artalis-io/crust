import Package

namespace CRust.PackageWitness
open CRust.Package

-- The instruction stream and entry state come from the obligation under review.
-- Only the per-edge public boundary facts come from the untrusted producer.
def check (i : Implementation) (s : Concrete) : List Action → List View → Bool
  | [], [] => decide (s = .consumed)
  | a :: ops, v :: vs =>
    match implementationStep i s a with
    | none => false
    | some t => decide (publicView t = v) && check i t ops vs
  | _, _ => false

theorem accepted_discharges (h : check i s ops facts = true) :
    run (implementationStep i) s ops = some .consumed := by
  induction ops generalizing s facts with
  | nil =>
    cases facts <;> simp_all [check,run]
  | cons a ops ih =>
    cases facts with
    | nil => simp [check] at h
    | cons v vs =>
      cases edge : implementationStep i s a with
      | none => simp [check,edge] at h
      | some t =>
        simp [check,edge] at h
        simpa [run,edge] using ih h.2

def action : String → Option Action
  | "m01" => some (.move .first .second)
  | "m10" => some (.move .second .first)
  | "b0" => some (.borrow .first)
  | "b1" => some (.borrow .second)
  | "end" => some .finish
  | "d0" => some (.destroy .first)
  | "d1" => some (.destroy .second)
  | "r0" => some (.readOwner .first)
  | "r1" => some (.readOwner .second)
  | _ => none

def fact : String → Option View
  | "1 0 -1" => some (.live .first false)
  | "1 0 0" => some (.live .first true)
  | "0 1 -1" => some (.live .second false)
  | "0 1 1" => some (.live .second true)
  | "0 0 -1" => some .consumed
  | _ => none

-- The named fixture matches the checked single-package IR example. The reader
-- cannot replace these obligations by changing the witness.
def verify (program witness : String) : Bool := Id.run do
  let i : Implementation := ⟨22,414,fun w => (allocations w).map obligation⟩
  let b : Builder := ⟨some ⟨152,7,.value 4,1⟩,some ⟨98,7,.literal 128,8⟩,22,some 414⟩
  let some w := construct i b | return false
  let some ops := (program.trim.splitOn " ").mapM action | return false
  let some facts := (witness.trim.splitOn ";").mapM fact | return false
  return check i (.live w .first false) ops facts
end CRust.PackageWitness

def main (args : List String) : IO UInt32 := do
  let [program,witness] := args | return 2
  let ok := CRust.PackageWitness.verify (← IO.FS.readFile program) (← IO.FS.readFile witness)
  IO.println (if ok then "accepted" else "rejected")
  return if ok then 0 else 1
