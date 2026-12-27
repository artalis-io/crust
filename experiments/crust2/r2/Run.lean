import Emit
#eval show IO Unit from do
  let some root ← IO.getEnv "CRUST2_REQUESTS" | throw (IO.userError "missing request directory")
  let paths ← System.FilePath.readDir root
  Crust2.Link.process ((paths.toList.map (·.path.toString)).mergeSort)
