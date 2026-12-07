import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the new public entries and the authenticated compatibility wrappers.
The original archived-root native comparisons are not repeated or relabelled.
This driver records evidence; the separate deterministic issuer checks every gate.
-/

open Lean

namespace AxiomCompatibleProviderAudit

private def candidateModule : Name := `AxiomDedekindTransportedCandidate
private def challengeModule : Name := `AxiomDedekindStableChallenge
private def adapterModule : Name := `AxiomDifferentiabilityCompatibility
private def quantitativeModule : Name :=
  `DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing
private def mainModule : Name := `DedekindZetaZeroFree.Main
private def statement : Name := `AxiomDedekindStableChallenge.statement
private def originalMain : Name := `AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero
private def originalQuantitative : Name :=
  `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]

private def families : Array (Name × String) := #[
  (challengeModule, "AxiomDedekindStableChallenge.olean"),
  (candidateModule, "AxiomDedekindTransportedCandidate.olean"),
  (adapterModule, "AxiomDifferentiabilityCompatibility.olean"),
  (quantitativeModule,
    "DedekindZetaZeroFree/Nonvanishing/Mellin/Quantitative/DedekindZetaNonvanishing.olean"),
  (mainModule, "DedekindZetaZeroFree/Main.olean")]

private def targets : Array (Name × Name × Name) := #[
  (`DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero, quantitativeModule,
    `AxiomDifferentiabilityCompatibility.nativeQuantitative),
  (`DedekindZetaZeroFree.dedekindZeta_ne_zero, mainModule,
    `DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero),
  (`AxiomDifferentiabilityCompatibility.nativeMain, adapterModule, originalMain),
  (`AxiomDifferentiabilityCompatibility.nativeQuantitative, adapterModule, originalQuantitative)]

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

private def comparison (env : Environment) (type : Expr) : IO Json := do
  match Kernel.isDefEq env {} type (mkConst statement) with
  | .ok result => pure <| Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)]
  | .error error => pure <| Json.mkObj [
      ("status", toJson "kernel-comparison-error"),
      ("comparisonCompleted", toJson false), ("matches", Json.null),
      ("error", toJson (← (error.toMessageData {}).toString))]

private def inspect (objects directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  for (name, relative) in families do
    exactPath name (objects / relative)
  let env ← importModules #[{module := mainModule, importAll := true}] {}
  let some (.defnInfo expected) := env.find? statement |
    throw (IO.userError "Missing unchanged native statement")
  let some (.thmInfo mainRoot) := env.find? originalMain |
    throw (IO.userError "Missing original archived Main proof")
  let some (.thmInfo quantitativeRoot) := env.find? originalQuantitative |
    throw (IO.userError "Missing original archived quantitative proof")
  unless expected.levelParams.isEmpty && mainRoot.levelParams.isEmpty &&
      quantitativeRoot.levelParams.isEmpty && owner env statement == challengeModule &&
      owner env originalMain == candidateModule && owner env originalQuantitative == candidateModule do
    throw (IO.userError "An original declaration's module owner or universe scope changed")
  writeJson (directory / "original-roots.json") <| Json.mkObj [
    ("originalMainName", toJson originalMain.toString),
    ("originalQuantitativeName", toJson originalQuantitative.toString),
    ("originalMainTypeExpr", toJson (reprStr mainRoot.type)),
    ("originalQuantitativeTypeExpr", toJson (reprStr quantitativeRoot.type)),
    ("originalMainProofExpr", toJson (reprStr mainRoot.value)),
    ("originalQuantitativeProofExpr", toJson (reprStr quantitativeRoot.value)),
    ("expectedStatementName", toJson statement.toString),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("originalNativeDefinitionalComparisonsRepeated", toJson false)]
  let mut reports : Array Json := #[]
  for (name, moduleName, dependency) in targets do
    let some (.thmInfo target) := env.find? name |
      throw (IO.userError s!"Missing exact theorem {name}")
    unless owner env name == moduleName && target.levelParams.isEmpty do
      throw (IO.userError s!"Theorem owner or universe scope changed: {name}")
    let direct := target.value.getUsedConstants
    unless direct.contains dependency do
      throw (IO.userError s!"The theorem lost its required proof dependency: {name} → {dependency}")
    let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
      {fileName := "AuditProvider", fileMap := default} {env}
    unless axioms.size == 3 && axioms.all standard.contains do
      throw (IO.userError s!"The theorem has an unexpected transitive axiom set: {name}: {axioms}")
    let nativeResult ← comparison env target.type
    reports := reports.push <| Json.mkObj [
      ("name", toJson name.toString), ("owner", toJson moduleName.toString),
      ("requiredDirectDependency", toJson dependency.toString),
      ("typeExpr", toJson (reprStr target.type)),
      ("proofExpr", toJson (reprStr target.value)),
      ("proofConstants", toJson (direct.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)),
      ("exactNativeComparison", nativeResult)]
    writeJson (directory / "theorems.json") (Json.arr reports)
  let mut imports : Array Json := #[]
  for name in env.allImportedModuleNames do
    let path ← IO.FS.realPath (← findOLean name)
    imports := imports.push <| Json.mkObj [
      ("module", toJson name.toString), ("olean", toJson path.toString)]
  writeJson (directory / "imports.json") (Json.arr imports)
  writeJson (directory / "audit-complete.json") <| Json.mkObj [
    ("schema", toJson "axiom-compatible-provider-audit-v1"),
    ("auditCompleted", toJson true), ("providerIssued", toJson false),
    ("privateImportsRequested", toJson true),
    ("allFiveFamilyPathsChecked", toJson true),
    ("originalNativeDefinitionalComparisonsRepeated", toJson false),
    ("importedModuleCount", toJson env.allImportedModuleNames.size),
    ("targets", toJson (targets.map fun (name, _, _) => name.toString)),
    ("families", toJson (families.map fun (name, _) => name.toString)),
    ("expectedStatementName", toJson statement.toString)]
  IO.println "AXIOM_COMPATIBLE_PROVIDER_AUDIT_COMPLETE targets=4 families=5"

private def smoke : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init, importAll := true}] {}
  match Kernel.isDefEq env {} (mkConst `True) (mkConst `True) with
  | .ok true => pure ()
  | _ => throw (IO.userError "Kernel comparison positive smoke failed")
  match Kernel.isDefEq env {} (mkConst `True) (mkConst `False) with
  | .ok false => pure ()
  | _ => throw (IO.userError "Kernel comparison negative smoke failed")
  IO.println "AXIOM_COMPATIBLE_PROVIDER_DRIVER_OK"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => smoke
  | ["inspect", objects, directory] => inspect ⟨objects⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke or inspect OBJECTS DIRECTORY")

end AxiomCompatibleProviderAudit

def main := AxiomCompatibleProviderAudit.main
