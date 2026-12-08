import ERH.StableCompactDirichlet
import Lean

/-! Diagnostic declaration index of the actual pinned upstream environment.
Ownership and dependency traversal adapt the repository's FullRebuildAudit
and SpectralDependencyAudit. Alpoge's imported mathematics stays attributed
to its source modules. This index issues no mathematical acceptance receipt. -/

open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192

#check ERH.StableCompactDirichlet.riemann_hypothesis

private def indexOwner (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]?.getD env.mainModule
  | none => env.mainModule

private def indexKind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient-kernel-primitive"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def indexNames (names : Array Name) : Json :=
  toJson (names.map Name.toString)

private def constructorAndRecursorDeps (ci : ConstantInfo) : Array Name := Id.run do
  let mut result := #[]
  match ci with
  | .inductInfo v => result := result ++ v.ctors.toArray
  | .recInfo v =>
    for rule in v.rules do
      result := (result.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return result

run_cmd do
  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "Use a legacy caller to load private proof bodies."
  for imp in env.header.modules do
    unless imp.importAll do
      throwError "Private import unavailable: {imp.module}"
  let some rootsFile ← liftIO <| IO.getEnv "ERH_INDEX_MODULES"
    | throwError "Missing exact upstream module inventory."
  let some output ← liftIO <| IO.getEnv "ERH_INDEX_OUTPUT"
    | throwError "Missing index output path."
  let some summary ← liftIO <| IO.getEnv "ERH_INDEX_SUMMARY"
    | throwError "Missing index summary path."
  let text ← liftIO <| IO.FS.readFile ⟨rootsFile⟩
  let requested := (text.splitOn "\n").filterMap fun line =>
    if line.isEmpty then none else some line.toName
  let imported := requested.filter fun n => env.header.moduleNames.contains n
  let missing := requested.filter fun n => !env.header.moduleNames.contains n
  let selected : NameSet := NameSet.ofList imported
  unless selected.contains "ERH.StableCompactDirichlet".toName do
    throwError "Exact bootstrap target is not present in the loaded environment."
  if imported.length < 2 then
    throwError "Upstream module selection unexpectedly empty."
  liftIO <| IO.println s!"INDEX_IMPORT_CANARY_PASS selected={imported.length} missing={missing.length}"
  let stream ← liftIO <| IO.FS.Handle.mk ⟨output⟩ .write
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  let mut missingTheoremBodies : Nat := 0
  for (name, _) in env.constants.toList do
    let sourceModule := indexOwner env name
    if selected.contains sourceModule then
      let some ci := env.checked.get.find? name
        | throwError "Missing checked declaration {name}."
      let value := ci.value? (allowOpaque := true)
      if ci.isTheorem then
        theoremCount := theoremCount + 1
        if value.isNone then missingTheoremBodies := missingTheoremBodies + 1
      let valueDeps := match value with
        | some expr => expr.getUsedConstants
        | none => #[]
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson sourceModule.toString),
        ("kind", toJson (indexKind ci)),
        ("typeExpr", toJson (reprStr ci.type)),
        ("typeConstants", indexNames ci.type.getUsedConstants),
        ("valueAvailable", toJson value.isSome),
        ("valueConstants", indexNames valueDeps),
        ("constructorRecursorConstants", indexNames (constructorAndRecursorDeps ci))]
      liftIO <| stream.putStr (row.compress ++ "\n")
      count := count + 1
      if count % 1000 == 0 then
        liftIO <| stream.flush
        liftIO <| IO.println s!"INDEX_PROGRESS declarations={count}"
  liftIO <| stream.flush
  let report := Json.mkObj [
    ("schema", toJson "erh-local-provider-index-v1"),
    ("requestedModules", indexNames requested.toArray),
    ("importedSourceModules", indexNames imported.toArray),
    ("notImportedSourceModules", indexNames missing.toArray),
    ("declarationCount", toJson count),
    ("theoremCount", toJson theoremCount),
    ("missingTheoremBodies", toJson missingTheoremBodies),
    ("legacyPrivateImports", toJson true),
    ("proofAcceptanceIssued", toJson false),
    ("independentKernelReplayPerformed", toJson false)]
  liftIO <| IO.FS.writeFile ⟨summary⟩ (report.pretty ++ "\n")
  liftIO <| IO.println s!"PROVIDER_INDEX_COMPLETE declarations={count} theorems={theoremCount} missingTheoremBodies={missingTheoremBodies}"
