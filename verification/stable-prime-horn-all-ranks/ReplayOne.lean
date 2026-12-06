import LeanChecker

open Lean

-- LeanChecker exports its own executable main. Evaluate precisely one module here.
#eval (show IO Unit from do
  let some name ← IO.getEnv "ERH_BATCH_MODULE"
    | throw <| IO.userError "expected ERH_BATCH_MODULE"
  let some expectedPath ← IO.getEnv "ERH_BATCH_OLEAN"
    | throw <| IO.userError "expected ERH_BATCH_OLEAN"
  let moduleName := name.toName
  if moduleName.isAnonymous then throw <| IO.userError "empty module"
  Lean.initSearchPath (← Lean.findSysroot)
  let actual ← IO.FS.realPath (← Lean.findOLean moduleName)
  let expected ← IO.FS.realPath ⟨expectedPath⟩
  unless actual == expected do
    throw <| IO.userError s!"{moduleName} resolved to {actual}, expected {expected}"
  replayFromImports moduleName
  IO.println s!"KERNEL_REPLAY {moduleName}")
