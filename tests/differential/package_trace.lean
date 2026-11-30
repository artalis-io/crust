-- Appended to Package.lean by package.py so the exact checked definitions execute.
open CRust.Package

def parseAction : String → Option Action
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

def canonical : Concrete → String
  | .consumed => "0 0 -1"
  | .live _ .first b => if b then "1 0 0" else "1 0 -1"
  | .live _ .second b => if b then "0 1 1" else "0 1 -1"

def trace (i : Implementation) : Concrete → List String → List String
  | _, [] => []
  | s, token :: tail =>
    match parseAction token >>= implementationStep i s with
    | none => ["reject"]
    | some t => canonical t :: trace i t tail

def main : IO Unit := do
  let i : Implementation := ⟨22, 414, fun w => (allocations w).map obligation⟩
  let b : Builder := ⟨some ⟨152, 7, .value 4, 1⟩,
                      some ⟨98, 7, .literal 128, 8⟩, 22, some 414⟩
  let some w := construct i b | throw (IO.userError "fixture could not seal")
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let ops := line.trim.splitOn " " |>.filter (· != "")
    output.putStrLn (String.intercalate ";" (trace i (.live w .first false) ops))
