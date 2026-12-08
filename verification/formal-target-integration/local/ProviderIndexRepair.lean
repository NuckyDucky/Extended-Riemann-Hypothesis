import ERH.StableCompactDirichlet
import Lean

/-! Repair the five incomplete v2 index rows, without repeating the full index.
All original declarations remain in the pinned compiled environment. -/

open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def repairOwner (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]?.getD env.mainModule
  | none => env.mainModule

private def repairKind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient-kernel-primitive"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def repairNames (names : Array Name) : Json :=
  toJson (names.map Name.toString)

private def repairExtra (ci : ConstantInfo) : Array Name := Id.run do
  let mut deps : Array Name := #[]
  match ci with
  | .inductInfo v => deps := v.ctors.toArray
  | .recInfo v =>
    for rule in v.rules do
      deps := (deps.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return (NameSet.ofList deps.toList).toArray.qsort Name.lt

run_cmd do
  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "Legacy caller required."
  for imp in env.header.modules do
    unless imp.importAll do
      throwError "Private import unavailable: {imp.module}"
  let some moduleFile ← liftIO <| IO.getEnv "ERH_INDEX_MODULES"
    | throwError "Missing original module inventory."
  let some nameFile ← liftIO <| IO.getEnv "ERH_INDEX_RETRY_NAMES"
    | throwError "Missing incomplete declaration inventory."
  let some output ← liftIO <| IO.getEnv "ERH_INDEX_OUTPUT"
    | throwError "Missing repair output path."
  let some summary ← liftIO <| IO.getEnv "ERH_INDEX_SUMMARY"
    | throwError "Missing repair summary path."
  let moduleText ← liftIO <| IO.FS.readFile ⟨moduleFile⟩
  let modules := (moduleText.splitOn "\n").filterMap fun line =>
    if line.isEmpty then none else some line.toName
  unless modules.length == 795 do
    throwError "Original module inventory count changed."
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Original module missing: {m}"
  let selected := NameSet.ofList modules
  let nameText ← liftIO <| IO.FS.readFile ⟨nameFile⟩
  let names := (nameText.splitOn "\n").filter fun line => !line.isEmpty
  unless names.length == 5 do
    throwError "Expected exactly five incomplete declarations."
  let stream ← liftIO <| IO.FS.Handle.mk ⟨output⟩ .write
  let mut completed : Array String := #[]
  for (name, _) in env.constants do
    let owner := repairOwner env name
    if selected.contains owner && names.contains name.toString then
      if completed.contains name.toString then
        throwError "Ambiguous declaration name: {name}"
      let some ci := env.checked.get.find? name
        | throwError "Missing checked declaration: {name}"
      let value := ci.value? (allowOpaque := true)
      if ci.isTheorem && value.isNone then
        throwError "Missing theorem body: {name}"
      liftIO <| IO.FS.writeFile ⟨summary ++ ".progress"⟩
        ((Json.mkObj [("currentDeclaration", toJson name.toString),
          ("completedNames", toJson completed)]).compress ++ "\n")
      liftIO <| IO.println s!"REPAIR_START {name}"
      let typeDeps := ci.type.getUsedConstants.qsort Name.lt
      let valueDeps := match value with
        | some expr => expr.getUsedConstants.qsort Name.lt
        | none => #[]
      let extraDeps := repairExtra ci
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (repairKind ci)),
        ("typeHash64", toJson (toString ci.type.hash)),
        ("levelParameters", repairNames ci.levelParams.toArray),
        ("typeConstants", repairNames typeDeps),
        ("typeScanComplete", toJson true),
        ("typeExpressionsExamined", Json.null),
        ("valueAvailable", toJson value.isSome),
        ("valueConstants", repairNames valueDeps),
        ("valueScanComplete", toJson value.isSome),
        ("valueExpressionsExamined", Json.null),
        ("constructorRecursorConstants", repairNames extraDeps),
        ("constructorRecursorScanComplete", toJson true),
        ("dependencyTraversalComplete", toJson true),
        ("scanMethod", toJson "Lean.Expr.getUsedConstants")]
      liftIO <| stream.putStr (row.compress ++ "\n")
      liftIO <| stream.flush
      completed := completed.push name.toString
      liftIO <| IO.println s!"REPAIR_DONE {name}"
  unless completed.size == names.length && names.all (fun n => completed.contains n) do
    throwError "Incomplete repair: {completed.size} of {names.length}"
  let report := Json.mkObj [
    ("schema", toJson "erh-local-provider-index-repair-v1"),
    ("requestedCount", toJson names.length),
    ("completedCount", toJson completed.size),
    ("completedNames", toJson completed),
    ("allRequestedScansComplete", toJson true),
    ("proofAcceptanceIssued", toJson false),
    ("independentKernelReplayPerformed", toJson false)]
  liftIO <| IO.FS.writeFile ⟨summary⟩ (report.pretty ++ "\n")
  liftIO <| IO.FS.writeFile ⟨summary ++ ".progress"⟩ (report.pretty ++ "\n")
  liftIO <| IO.println s!"REPAIR_COMPLETE {completed.size} / {names.length}"
