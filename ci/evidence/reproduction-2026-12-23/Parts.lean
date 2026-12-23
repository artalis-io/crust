import Lean
open Lean
-- Diagnostic only. Only open locally compiled and digest-checked artifacts.
def main (args : List String) : IO Unit := do
  let [file, dir] := args | throw (IO.userError "expected file and output directory")
  let (m, _) ← readModuleData file
  let save := fun (n : String) (data : ModuleData) =>
    saveModuleData (System.FilePath.mk dir / n) `ResourceCFG data
  IO.println s!"{m.constants.size} constants, {m.entries.size} extensions"
  save "constants" { m with entries := #[] }
  save "extensions" { m with constants := #[], constNames := #[], extraConstNames := #[] }
  for e in m.entries, i in [:m.entries.size] do
    if !e.2.isEmpty then
      IO.println s!"{i} {e.1} {e.2.size}"
      save s!"ext{i}" { (default : ModuleData) with entries := #[e] }
