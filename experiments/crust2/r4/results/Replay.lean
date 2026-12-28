import Reference
import Packets
open Crust2.Flow
#eval show IO Unit from do
  let root ← IO.getEnv "W"
  replay ((root.getD "") ++ "/trial.json") p7 [(s7_0,q7_0)]
