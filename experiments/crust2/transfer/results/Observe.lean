import Reference
open Lean Crust2.Link Crust2.Flow
#eval show IO Unit from do
  let some file ← IO.getEnv "ROW_INPUT" | throw (IO.userError "missing invocation")
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let t ← IO.monoNanosNow
  let vc ← IO.ofExcept (generatePacket (get data "source"))
  let elapsed := (← IO.monoNanosNow) - t
  let agreed := vc == get data "vc"
  let blocked := (arr vc "conditions").any fun r => str r "status" == "blocked"
  let start ← IO.monoNanosNow
  let result := if blocked then runOne data [] [] else do
    let instructions ← compileProgram (get data "source") (get data "layouts")
    return Json.mkObj [("awaitingBindings",toJson instructions.length)]
  let output := match result with
    | .error msg => Json.mkObj [("error",toJson msg)]
    | .ok row => row
  let ns := (← IO.monoNanosNow) - start
  IO.println (Json.mkObj [("agreement",toJson agreed),("generation_ns",toJson elapsed),
    ("decision_ns",toJson ns),("reference",output),("vc",vc)]).compress
