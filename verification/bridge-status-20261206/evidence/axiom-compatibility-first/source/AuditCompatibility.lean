import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Inspect exact compatibility wrappers; never issue an original native provider. -/

open Lean

namespace AxiomCompatibilityAudit

private def candidateModule : Name := `AxiomDedekindTransportedCandidate
private def challengeModule : Name := `AxiomDedekindStableChallenge
private def adapterModule : Name := `AxiomDifferentiabilityCompatibility
private def statement : Name := `AxiomDedekindStableChallenge.statement
private def originalMain : Name := `AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero
private def originalQuantitative : Name :=
  `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
private def targets : Array Name := #[
  `AxiomDifferentiabilityCompatibility.hasFDerivAtFilter_iff,
  `AxiomDifferentiabilityCompatibility.hasFDerivWithinAt_iff,
  `AxiomDifferentiabilityCompatibility.differentiableWithinAt_iff,
  `AxiomDifferentiabilityCompatibility.differentiableOn_iff,
  `AxiomDifferentiabilityCompatibility.nativeMain,
  `AxiomDifferentiabilityCompatibility.nativeQuantitative]

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

private def exactPath (name : Name) (requested : System.FilePath) : IO Unit := do
  let actual ← IO.FS.realPath (← findOLean name)
  let expected ← IO.FS.realPath requested
  unless actual == expected do
    throw (IO.userError s!"{name} resolves to {actual}, expected {expected}")

private def owner (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.allImportedModuleNames[index.toNat]!
  | none => .anonymous

private def nativeComparison (env : Environment) (type : Expr) : IO Json := do
  match Kernel.isDefEq env {} type (mkConst statement) with
  | .ok result => pure <| Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)]
  | .error error => pure <| Json.mkObj [
      ("status", toJson "kernel-comparison-error"),
      ("comparisonCompleted", toJson false), ("matches", Json.null),
      ("error", toJson (← (error.toMessageData {}).toString))]

private def inspect (candidate challenge adapter directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  exactPath candidateModule candidate
  exactPath challengeModule challenge
  exactPath adapterModule adapter
  let env ← importModules #[{module := challengeModule, importAll := true},
    {module := `Mathlib.Analysis.CStarAlgebra.Classes, importAll := true},
    {module := candidateModule, importAll := true},
    {module := adapterModule, importAll := true}] {}
  let some (.thmInfo mainRoot) := env.find? originalMain |
    throw (IO.userError "Missing exact original main root")
  let some (.thmInfo quantitativeRoot) := env.find? originalQuantitative |
    throw (IO.userError "Missing exact original quantitative root")
  let some (.defnInfo expected) := env.find? statement |
    throw (IO.userError "Missing unchanged native statement")
  unless mainRoot.levelParams.isEmpty && quantitativeRoot.levelParams.isEmpty &&
      mainRoot.type == quantitativeRoot.type && owner env originalMain == candidateModule &&
      owner env originalQuantitative == candidateModule && owner env statement == challengeModule do
    throw (IO.userError "Original root identity, universe or module ownership differs")
  writeJson (directory / "original-root-types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("transportedName", toJson originalMain.toString),
    ("quantitativeName", toJson originalQuantitative.toString),
    ("rootTypesIdentical", toJson true), ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr mainRoot.type)),
    ("originalMainProofExpr", toJson (reprStr mainRoot.value)),
    ("originalQuantitativeProofExpr", toJson (reprStr quantitativeRoot.value)),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size)]
  let mut prerequisites : Array Json := #[]
  for name in #[`HasFDerivAtFilter, `AxiomMainArchived.HasFDerivAtFilter,
      `hasFDerivAtFilter_iff_isLittleO, `AxiomMainArchived.hasFDerivAtFilter_iff_isLittleO] do
    let some info := env.find? name | throw (IO.userError s!"Missing inspected prerequisite {name}")
    let kind ← match info with
      | .inductInfo _ => pure "inductive"
      | .thmInfo _ => pure "theorem"
      | _ => throw (IO.userError s!"Prerequisite kind changed: {name}")
    prerequisites := prerequisites.push <| Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind),
      ("typeExpr", toJson (reprStr info.type)),
      ("valueExpr", match info.value? (allowOpaque := true) with
        | some value => toJson (reprStr value)
        | none => Json.null)]
  writeJson (directory / "inspected-prerequisites.json") (Json.arr prerequisites)
  let mut reports : Array Json := #[]
  for name in targets do
    let some (.thmInfo target) := env.find? name | throw (IO.userError s!"Missing compatibility theorem {name}")
    unless owner env name == adapterModule && target.levelParams.isEmpty do
      throw (IO.userError s!"Compatibility theorem ownership or universes differ: {name}")
    let direct := target.value.getUsedConstants
    let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
      {fileName := "AuditCompatibility", fileMap := default} {env}
    let standardOnly := axioms.all standard.contains
    unless standardOnly do
      throw (IO.userError s!"Unexpected compatibility theorem axioms: {name}: {axioms}")
    let nativeWrapper := name == `AxiomDifferentiabilityCompatibility.nativeMain ||
      name == `AxiomDifferentiabilityCompatibility.nativeQuantitative
    let requiredOriginal := if name == `AxiomDifferentiabilityCompatibility.nativeMain then
      originalMain else originalQuantitative
    if nativeWrapper then
      unless direct.contains requiredOriginal && axioms.size == 3 do
        throw (IO.userError s!"Wrapper lost its own exact original proof or standard root axiom set: {name}")
    if name == `AxiomDifferentiabilityCompatibility.hasFDerivAtFilter_iff then
      unless direct.contains `AxiomMainArchived.hasFDerivAtFilter_iff_isLittleO &&
          direct.contains `hasFDerivAtFilter_iff_isLittleO do
        throw (IO.userError "Compatibility did not use both inspected equivalence theorems")
    let comparison ← if nativeWrapper then nativeComparison env target.type else pure Json.null
    let report := Json.mkObj [
      ("name", toJson name.toString), ("owner", toJson adapterModule.toString),
      ("typeExpr", toJson (reprStr target.type)), ("proofExpr", toJson (reprStr target.value)),
      ("proofConstants", toJson (direct.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("standardAxiomsOnly", toJson standardOnly),
      ("nativeWrapper", toJson nativeWrapper), ("exactNativeComparison", comparison)]
    reports := reports.push report
    writeJson (directory / "theorems.json") (Json.arr reports)
  writeJson (directory / "audit-complete.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("compatibilityAuditCompleted", toJson true), ("independentReplayPerformed", toJson false),
    ("originalProviderGatesRun", toJson false), ("originalCandidateUnchanged", toJson true),
    ("targets", toJson (targets.map Name.toString)), ("adapterModule", toJson adapterModule.toString),
    ("expectedStatementName", toJson statement.toString)]
  IO.println s!"AXIOM_COMPATIBILITY_AUDIT_COMPLETE targets={targets.size} providerIssued=false"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => IO.println "AXIOM_COMPATIBILITY_AUDIT_DRIVER_OK"
  | ["inspect", candidate, challenge, adapter, directory] =>
      inspect ⟨candidate⟩ ⟨challenge⟩ ⟨adapter⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke or inspect CANDIDATE CHALLENGE ADAPTER DIRECTORY")

end AxiomCompatibilityAudit

def main := AxiomCompatibilityAudit.main
