open CRust.Package

def checkRow : List Nat → String
  | [alias, target, reversed, count, childDomain, childExtent, parentDomain, parentExtent] => Id.run do
    let ch : Allocation := ⟨if alias = 1 then 0 else 1, 1, .value 1, 1⟩
    let pa : Allocation := ⟨0, 2, .literal 128, 8⟩
    let first : Release := ⟨ch.base, childDomain, .value childExtent⟩
    let second : Release := ⟨pa.base, parentDomain, .literal parentExtent⟩
    let effects := (List.range count).map fun k =>
      if (k == 0) != (reversed != 0) then first else second
    let i : Implementation := ⟨17, 0, fun _ => effects⟩
    let result := construct i ⟨some ch,some pa,17,some target⟩
    return if result.isSome then "accept" else "reject"
  | _ => "invalid"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (checkRow ((line.trim.splitOn " ").filterMap String.toNat?))
