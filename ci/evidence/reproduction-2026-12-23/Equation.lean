import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [x] := args | throw (IO.userError "expected local module")
  let (a, _) ← readModuleData x
  for c in a.constants do
    if c.name.toString.startsWith "CRust.ResourceCFG.splitEmbedded.eq_" then
      IO.println c.name
      IO.println (repr c.type)
