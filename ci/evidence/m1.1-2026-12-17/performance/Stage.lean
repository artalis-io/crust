import ResourceCFG
open CRust.ResourceCFG
def stage (which path : String) : IO Unit := do
  let s ← readGraph path
  match which with
  | "contract" => IO.println (inputContract s)
  | "decode-flat" => IO.println (decodeFunctionGraph s).isSome
  | "decode" => IO.println (decodeCallerCLI s).isSome
  | "summary" => IO.println ((decodeFunctionGraph s).bind summaryOf).isSome
  | _ => IO.println "?"
