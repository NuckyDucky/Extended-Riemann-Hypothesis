import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the canonical entry and the authenticated compatibility dependency chain.
The original archived-root mismatch is not recomputed or relabeled here.
-/

open Lean

namespace HuCompatibleProviderAudit

private def candidateModule : Name := `HuTransportedCandidate
private def challengeModule : Name := `HeckeStableChallenge
private def adapterModule : Name := `HuDifferentiabilityCompatibility
private def entryModule : Name := `HeckeSevenEighthsSolution
private def statement : Name := `HeckeSevenEighths.heckeL_zeroFreeStatement
private def originalRoot : Name := `HuArchived.HeckeSevenEighths.heckeL_zeroFree
private def wrapper : Name := `HuDifferentiabilityCompatibility.nativeHecke
private def entry : Name := `HeckeSevenEighths.heckeL_zeroFree
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
private def adapterTargets : Array Name := #[
  `HuDifferentiabilityCompatibility.hasFDerivAtFilter_iff,
  `HuDifferentiabilityCompatibility.hasFDerivWithinAt_iff,
  `HuDifferentiabilityCompatibility.differentiableWithinAt_iff,
  `HuDifferentiabilityCompatibility.differentiableOn_iff,
  `HuDifferentiabilityCompatibility.nativeHecke]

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

private def comparison (env : Environment) (left right : Expr) : IO Json := do
  match Kernel.isDefEq env {} left right with
  | .ok result => pure <| Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)]
  | .error error => pure <| Json.mkObj [
      ("status", toJson "kernel-comparison-error"),
      ("comparisonCompleted", toJson false), ("matches", Json.null),
      ("error", toJson (← (error.toMessageData {}).toString))]

private def requireDirect (value : Expr) (required : Name) : IO Unit := do
  unless value.getUsedConstants.contains required do
    throw (IO.userError s!"The exact direct proof dependency is missing: {required}")

private def smoke : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init, importAll := true}] {}
  let original := `HuProviderSmoke.original
  let adapted := `HuProviderSmoke.adapted
  let native := `HuProviderSmoke.native
  let mut checked := env
  for (name, value) in #[(original, mkConst `True.intro),
      (adapted, mkConst original), (native, mkConst adapted)] do
    let declaration := Declaration.thmDecl {
      name, levelParams := [], type := mkConst `True, value }
    checked ← match checked.addDeclCore 2000000 65536 declaration none (doCheck := true) with
      | .ok next => pure next
      | .error error => throw (IO.userError (← (error.toMessageData {}).toString))
  let some (.thmInfo proof) := checked.find? native |
    throw (IO.userError "Missing checked smoke entry")
  requireDirect proof.value adapted
  unless proof.value == mkConst adapted do
    throw (IO.userError "Smoke entry did not preserve its direct checked wrapper")
  match Kernel.isDefEq checked {} proof.type (mkConst `True) with
  | .ok true => pure ()
  | _ => throw (IO.userError "Exact smoke entry type did not match")
  match Kernel.isDefEq checked {} proof.type (mkConst `False) with
  | .ok false => pure ()
  | _ => throw (IO.userError "Changed smoke statement was not rejected")
  let missingDependencyRejected ← try
      requireDirect proof.value original
      pure false
    catch _ => pure true
  unless missingDependencyRejected do
    throw (IO.userError "A missing direct dependency was not rejected")
  IO.println "HU_COMPATIBLE_PROVIDER_SEMANTIC_SMOKE exact-type=1 mismatch=1 direct-chain=1 missing-dependency-rejection=1"

private def inspect (objects directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  for name in #[challengeModule, candidateModule, adapterModule, entryModule] do
    exactPath name (objects / (name.toString ++ ".olean"))
  let env ← importModules #[{module := entryModule, importAll := true}] {}
  let some (.thmInfo original) := env.find? originalRoot |
    throw (IO.userError "The exact archived Hu root is missing")
  let some (.defnInfo nativeStatement) := env.find? statement |
    throw (IO.userError "The original native statement is missing")
  unless original.levelParams.isEmpty && owner env originalRoot == candidateModule &&
      nativeStatement.levelParams.isEmpty && owner env statement == challengeModule do
    throw (IO.userError "The original root or native statement ownership/universes changed")
  writeJson (directory / "original-root-types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("transportedName", toJson originalRoot.toString),
    ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr original.type)),
    ("originalRootProofExpr", toJson (reprStr original.value)),
    ("expectedExpandedExpr", toJson (reprStr nativeStatement.value)),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size)]
  let mut reports : Array Json := #[]
  for name in adapterTargets.push entry do
    let some (.thmInfo proof) := env.find? name |
      throw (IO.userError s!"Missing theorem in the native dependency chain: {name}")
    let isEntry := name == entry
    let expectedOwner := if isEntry then entryModule else adapterModule
    unless owner env name == expectedOwner && proof.levelParams.isEmpty do
      throw (IO.userError s!"Unexpected theorem module or universes: {name}")
    let direct := proof.value.getUsedConstants
    if isEntry then
      unless proof.value == mkConst wrapper do
        throw (IO.userError "Canonical entry must be the exact checked nativeHecke proof constant")
    if name == wrapper then
      requireDirect proof.value originalRoot
      requireDirect proof.value `HuDifferentiabilityCompatibility.differentiableOn_iff
    if name == adapterTargets[0]! then
      requireDirect proof.value `HuArchived.hasFDerivAtFilter_iff_isLittleO
      requireDirect proof.value `hasFDerivAtFilter_iff_isLittleO
    let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
      {fileName := "AuditProvider", fileMap := default} {env}
    let standardOnly := axioms.all standard.contains
    unless standardOnly && (!(isEntry || name == wrapper) || axioms.size == 3) do
      throw (IO.userError s!"Unexpected transitive axiom set: {name}: {axioms}")
    let exactNative ← if isEntry || name == wrapper then
        comparison env proof.type (mkConst statement)
      else pure Json.null
    reports := reports.push <| Json.mkObj [
      ("name", toJson name.toString), ("owner", toJson expectedOwner.toString),
      ("typeExpr", toJson (reprStr proof.type)), ("proofExpr", toJson (reprStr proof.value)),
      ("proofConstants", toJson (direct.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("standardAxiomsOnly", toJson standardOnly),
      ("canonicalEntry", toJson isEntry), ("nativeWrapper", toJson (name == wrapper)),
      ("proofIsDirectWrapperConstant", toJson (isEntry && proof.value == mkConst wrapper)),
      ("exactNativeComparison", exactNative)]
    writeJson (directory / "theorems.json") (Json.arr reports)
  writeJson (directory / "audit-complete.json") <| Json.mkObj [
    ("schema", toJson "hu-compatible-provider-audit-v1"),
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("nativeEntryAuditCompleted", toJson true),
    ("freshOriginalWitnessChecksPerformed", toJson false),
    ("originalMismatchRechecked", toJson false),
    ("independentEntryReplayPerformed", toJson false),
    ("expectedStatementName", toJson statement.toString),
    ("targets", toJson ((adapterTargets.push entry).map Name.toString)),
    ("resolvedObjectFamilies", toJson ((#[challengeModule, candidateModule, adapterModule, entryModule]).map Name.toString))]
  IO.println "HU_COMPATIBLE_PROVIDER_ENTRY_AUDIT_COMPLETE targets=6 providerIssued=false"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => do
      smoke
      IO.println "HU_COMPATIBLE_PROVIDER_AUDIT_DRIVER_OK"
  | ["inspect", objects, directory] => inspect ⟨objects⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke or inspect OBJECT_DIRECTORY REPORT_DIRECTORY")

end HuCompatibleProviderAudit

def main := HuCompatibleProviderAudit.main
