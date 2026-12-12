import ERH.StableCompactDirichlet
import Lean

/-! Diagnostic declaration index of the actual pinned upstream environment.
Ownership and dependency traversal adapt the repository's FullRebuildAudit
and SpectralDependencyAudit. Alpoge's imported mathematics stays attributed
to its source modules. This index issues no mathematical acceptance receipt.

Version 2 avoids unbounded Repr expansion of Expr, which generated a 29 GB
partial index on Windows. The authoritative full types stay in the pinned
compiled environment. The JSONL records contain compact type hashes and
actual direct dependencies, with explicit bounded-scan completeness. -/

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

-- Bound expression visits, including duplicates, independently for every
-- declaration/recursor family. An incomplete traversal is never called exact.
-- Unlike Repr, this does not expand every path in the expression DAG.
private def scanLimit : Nat := 500000

private structure DependencyScan where
  constants : Array Name := #[]
  examined : Nat := 0
  complete : Bool := true

private def scanConstants (roots : Array Expr) (initial : Array Name := #[]) :
    DependencyScan := Id.run do
  let mut pending := roots
  let mut seen : Std.HashSet Expr := {}
  let mut names : NameSet := NameSet.ofList initial.toList
  let mut examined := 0
  while !pending.isEmpty && decide (examined < scanLimit) do
    let expr := pending.back!
    pending := pending.pop
    examined := examined + 1
    unless seen.contains expr do
      seen := seen.insert expr
      match expr with
      | .forallE _ d b _ => pending := (pending.push d).push b
      | .lam _ d b _ => pending := (pending.push d).push b
      | .letE _ t v b _ => pending := ((pending.push t).push v).push b
      | .app f a => pending := (pending.push f).push a
      | .mdata _ b => pending := pending.push b
      | .proj typeName _ b =>
        names := names.insert typeName
        pending := pending.push b
      | .const c _ => names := names.insert c
      | _ => pure ()
  return { constants := names.toArray.qsort Name.lt, examined := examined,
           complete := pending.isEmpty }

private def constructorAndRecursorScan (ci : ConstantInfo) : DependencyScan := Id.run do
  match ci with
  | .inductInfo v => return scanConstants #[] v.ctors.toArray
  | .recInfo v =>
    let mut expressions : Array Expr := #[]
    let mut constructors : Array Name := #[]
    for rule in v.rules do
      constructors := constructors.push rule.ctor
      expressions := expressions.push rule.rhs
    return scanConstants expressions constructors
  | _ => return {}

-- Positive control against the compiler's own sharing-aware constant scan.
-- This checks the traversal on the actual imported bootstrap theorem's type.
private def checkScan (e : Expr) : Bool :=
  let actual := scanConstants #[e]
  actual.complete &&
    actual.constants == e.getUsedConstants.qsort Name.lt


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
  let some control := env.checked.get.find? "ERH.StableCompactDirichlet.riemann_hypothesis".toName
    | throwError "Bootstrap theorem missing from checked environment."
  unless checkScan control.type do
    throwError "Compact scanner disagrees with Lean's own dependency traversal."
  let progressPath := summary ++ ".progress"
  liftIO <| IO.FS.writeFile ⟨progressPath⟩
    "{\"phase\":\"import_canary_passed\",\"declarationCount\":0}\n"
  liftIO <| IO.println s!"INDEX_IMPORT_CANARY_PASS selected={imported.length} missing={missing.length}"
  let stream ← liftIO <| IO.FS.Handle.mk ⟨output⟩ .write
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  let mut missingTheoremBodies : Nat := 0
  let mut incompleteScans : Nat := 0
  -- Iterate the staged constant map directly; do not allocate a full toList.
  for (name, _) in env.constants do
    let sourceModule := indexOwner env name
    if selected.contains sourceModule then
      let some ci := env.checked.get.find? name
        | throwError "Missing checked declaration {name}."
      let value := ci.value? (allowOpaque := true)
      if ci.isTheorem then
        theoremCount := theoremCount + 1
        if value.isNone then missingTheoremBodies := missingTheoremBodies + 1
      let typeScan := scanConstants #[ci.type]
      let valueScan := match value with
        | some expr => scanConstants #[expr]
        | none => ({} : DependencyScan)
      let extraScan := constructorAndRecursorScan ci
      let complete := typeScan.complete && valueScan.complete && extraScan.complete
      unless complete do
        incompleteScans := incompleteScans + 1
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson sourceModule.toString),
        ("kind", toJson (indexKind ci)),
        ("typeHash64", toJson (toString ci.type.hash)),
        ("levelParameters", indexNames ci.levelParams.toArray),
        ("typeConstants", indexNames typeScan.constants),
        ("typeScanComplete", toJson typeScan.complete),
        ("typeExpressionsExamined", toJson typeScan.examined),
        ("valueAvailable", toJson value.isSome),
        ("valueConstants", indexNames valueScan.constants),
        ("valueScanComplete", toJson (value.isSome && valueScan.complete)),
        ("valueExpressionsExamined", toJson valueScan.examined),
        ("constructorRecursorConstants", indexNames extraScan.constants),
        ("constructorRecursorScanComplete", toJson extraScan.complete),
        ("dependencyTraversalComplete", toJson complete)]
      liftIO <| stream.putStr (row.compress ++ "\n")
      count := count + 1
      if count % 100 == 0 then
        liftIO <| stream.flush
        let progress := Json.mkObj [
          ("phase", toJson "indexing"),
          ("declarationCount", toJson count),
          ("theoremCount", toJson theoremCount),
          ("missingTheoremBodies", toJson missingTheoremBodies),
          ("incompleteDependencyScans", toJson incompleteScans)]
        liftIO <| IO.FS.writeFile ⟨progressPath⟩ (progress.compress ++ "\n")
        liftIO <| IO.println s!"INDEX_PROGRESS declarations={count} incomplete={incompleteScans}"
  liftIO <| stream.flush
  let report := Json.mkObj [
    ("schema", toJson "erh-local-provider-index-v2"),
    ("fullTypeStorage", toJson "Pinned compiled declaration, resolved by module and name; not expanded to text"),
    ("typeHashIsEqualityProof", toJson false),
    ("expressionVisitLimitPerScan", toJson scanLimit),
    ("incompleteDependencyScans", toJson incompleteScans),
    ("indexTraversalCompleted", toJson true),
    ("allSelectedDependencyScansComplete", toJson (incompleteScans == 0 && missingTheoremBodies == 0)),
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
  liftIO <| IO.FS.writeFile ⟨progressPath⟩ (report.pretty ++ "\n")
  liftIO <| IO.println s!"PROVIDER_INDEX_COMPLETE declarations={count} theorems={theoremCount} missingTheoremBodies={missingTheoremBodies} incompleteScans={incompleteScans}"
