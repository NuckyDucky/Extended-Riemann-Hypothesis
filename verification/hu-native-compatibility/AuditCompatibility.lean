import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.InstantiateLevelParams

/-! Inspect exact compatibility wrappers; never issue an original native provider. -/

open Lean

namespace HuCompatibilityAudit

private def candidateModule : Name := `HuTransportedCandidate
private def challengeModule : Name := `HeckeStableChallenge
private def adapterModule : Name := `HuDifferentiabilityCompatibility
private def statement : Name := `HeckeSevenEighths.heckeL_zeroFreeStatement
private def originalMain : Name := `HuArchived.HeckeSevenEighths.heckeL_zeroFree
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
private def targets : Array Name := #[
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

private def nativeComparison (env : Environment) (type : Expr) : IO Json := do
  match Kernel.isDefEq env {} type (mkConst statement) with
  | .ok result => pure <| Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)]
  | .error error => pure <| Json.mkObj [
      ("status", toJson "kernel-comparison-error"),
      ("comparisonCompleted", toJson false), ("matches", Json.null),
      ("error", toJson (← (error.toMessageData {}).toString))]

-- Preserve every quantified domain and binder while extracting only the final
-- Iff right side. No instance, hypothesis, function or filter is supplied here.
private def rhsProp : Expr → IO Expr
  | .forallE name domain body binderInfo => do
      return .forallE name domain (← rhsProp body) binderInfo
  | expression => do
      let arguments := expression.getAppArgs
      unless expression.getAppFn.isConstOf `Iff && arguments.size == 2 do
        throw (IO.userError "Expected a final Iff after the actual theorem's full forall prefix")
      return arguments[1]!

private def requireProp (env : Environment) (levelParams : List Name) (expression : Expr) : IO Unit := do
  unless !expression.hasLooseBVars do
    throw (IO.userError "Extracted RHS proposition has an unbound variable")
  let type ← match Kernel.check env {} expression with
    | .ok value => pure value
    | .error error => throw (IO.userError (← (error.toMessageData {}).toString))
  let normalized ← match Kernel.whnf env {} type with
    | .ok value => pure value
    | .error error => throw (IO.userError (← (error.toMessageData {}).toString))
  unless normalized == mkSort .zero do
    throw (IO.userError "Extracted closed RHS expression is not a proposition")
  -- Kernel.check's debug API ignores undeclared universe names. A temporary
  -- safe Prop-valued definition checks the exact declared level scope too.
  -- This defines a proposition; it does not assert or prove that proposition.
  let declaration := Declaration.defnDecl {
    name := `HuCompatibilityPreflight.checkedRhsProp,
    levelParams, type := mkSort .zero, value := expression,
    hints := .opaque, safety := .safe }
  match env.addDeclCore 2000000 65536 declaration none (doCheck := true) with
  | .ok _ => pure ()
  | .error error => throw (IO.userError (← (error.toMessageData {}).toString))

private def expressionComparison (env : Environment) (left right : Expr) : IO (Json × Bool) := do
  match Kernel.isDefEq env {} left right with
  | .ok result => pure (Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)], result)
  | .error error => pure (Json.mkObj [
      ("status", toJson "kernel-comparison-error"),
      ("comparisonCompleted", toJson false), ("matches", Json.null),
      ("error", toJson (← (error.toMessageData {}).toString))], false)

private def preflight (candidate challenge directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  exactPath candidateModule candidate
  exactPath challengeModule challenge
  let env ← importModules #[{module := challengeModule, importAll := true},
    {module := `Mathlib.Analysis.CStarAlgebra.Classes, importAll := true},
    {module := candidateModule, importAll := true}] {}
  let some (.thmInfo root) := env.find? originalMain |
    throw (IO.userError "Missing exact original Hu root")
  let some (.defnInfo expected) := env.find? statement |
    throw (IO.userError "Missing unchanged native statement")
  unless root.levelParams.isEmpty && owner env originalMain == candidateModule &&
      owner env statement == challengeModule do
    throw (IO.userError "Original Hu root ownership or universe parameters changed")
  writeJson (directory / "original-root-types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("transportedName", toJson originalMain.toString),
    ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr root.type)),
    ("originalRootProofExpr", toJson (reprStr root.value)),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size)]
  let archivedName := `HuArchived.hasFDerivAtFilter_iff_isLittleO
  let nativeName := `hasFDerivAtFilter_iff_isLittleO
  let some (.thmInfo archived) := env.find? archivedName |
    throw (IO.userError "Actual archived iff-isLittleO theorem is absent or not a theorem")
  let some (.thmInfo native) := env.find? nativeName |
    throw (IO.userError "Actual native iff-isLittleO theorem is absent or not a theorem")
  unless owner env archivedName == candidateModule && owner env nativeName != candidateModule do
    throw (IO.userError "The iff theorems have unexpected module owners")
  let inputs := [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("archivedName", toJson archivedName.toString), ("nativeName", toJson nativeName.toString),
    ("archivedTypeExpr", toJson (reprStr archived.type)),
    ("nativeTypeExpr", toJson (reprStr native.type)),
    ("archivedLevelParameters", toJson (archived.levelParams.map Name.toString)),
    ("nativeLevelParameters", toJson (native.levelParams.map Name.toString)),
    ("extraction", toJson "all original forall domains and binder order retained; final Iff RHS only")]
  writeJson (directory / "iff-inputs.json") (Json.mkObj inputs)
  unless archived.levelParams.length == native.levelParams.length do
    throw (IO.userError "The actual iff theorem universe-parameter arities differ")
  let levels := native.levelParams.map Level.param
  let archivedRhs ← rhsProp (archived.type.instantiateLevelParams archived.levelParams levels)
  let nativeRhs ← rhsProp native.type
  writeJson (directory / "iff-rhs-inputs.json") <| Json.mkObj (inputs ++ [
    ("archivedRhsPropExpr", toJson (reprStr archivedRhs)),
    ("nativeRhsPropExpr", toJson (reprStr nativeRhs)),
    ("universeAlignment", toJson "positional native level parameters")])
  requireProp env native.levelParams archivedRhs
  requireProp env native.levelParams nativeRhs
  let (comparison, rhsMatches) ← expressionComparison env archivedRhs nativeRhs
  writeJson (directory / "iff-rhs-comparison.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("bothClosedPropsKernelChecked", toJson true),
    ("exactLevelParameterScopesKernelChecked", toJson true),
    ("ephemeralDefinitionsExported", toJson false), ("comparison", comparison),
    ("newCompatibilityProofChecked", toJson false)]
  -- This gate authorizes the proof attempt only. No theorem is created by
  -- comparing expressions, and the original theorem has not been replaced.
  unless rhsMatches do
    throw (IO.userError "The actual common RHS did not complete a match; see iff-rhs-comparison.json for mismatch versus error")
  IO.println "HU_COMPATIBILITY_PREFLIGHT common-rhs-checked; providerIssued=false"

private def semanticSmoke : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init, importAll := true}] {}
  let equality := mkAppN (mkConst `Eq [.succ .zero]) #[mkConst `Nat, .bvar 0, .bvar 0]
  let quantify := fun body => Expr.forallE `n (mkConst `Nat) body .default
  let first := quantify (mkApp2 (mkConst `Iff) (mkConst `True) equality)
  let second := quantify (mkApp2 (mkConst `Iff) (mkConst `False) equality)
  let wrong := quantify (mkApp2 (mkConst `Iff) (mkConst `True) (mkConst `False))
  let left ← rhsProp first
  let right ← rhsProp second
  let rejected ← rhsProp wrong
  requireProp env [] left
  requireProp env [] right
  requireProp env [] rejected
  unless left == quantify equality do
    throw (IO.userError "RHS extraction did not retain its binding forall domain")
  match Kernel.isDefEq env {} left right with
  | .ok true => pure ()
  | _ => throw (IO.userError "Equal closed RHS propositions were not recognized")
  match Kernel.isDefEq env {} left rejected with
  | .ok false => pure ()
  | _ => throw (IO.userError "Different RHS propositions were not rejected")
  let malformedRejected ← try
      let _ ← rhsProp (mkConst `True)
      pure false
    catch _ => pure true
  unless malformedRejected do
    throw (IO.userError "A non-Iff terminal was not rejected")
  let u := Level.param `u
  let parametricEquality := mkAppN (mkConst `Eq [.succ u]) #[.bvar 1, .bvar 0, .bvar 0]
  let quantifyParametric := fun body => Expr.forallE `α (mkSort (.succ u))
    (.forallE `x (.bvar 0) body .default) .default
  let parametricLeft ← rhsProp (quantifyParametric (mkApp2 (mkConst `Iff) (mkConst `True) parametricEquality))
  let parametricRight ← rhsProp (quantifyParametric (mkApp2 (mkConst `Iff) (mkConst `False) parametricEquality))
  requireProp env [`u] parametricLeft
  requireProp env [`u] parametricRight
  unless parametricLeft == quantifyParametric parametricEquality do
    throw (IO.userError "Parametric RHS extraction narrowed or changed its universe")
  match Kernel.isDefEq env {} parametricLeft parametricRight with
  | .ok true => pure ()
  | _ => throw (IO.userError "Equal parametric RHS propositions were not recognized")
  let undeclaredUniverseRejected ← try
      requireProp env [] parametricLeft
      pure false
    catch _ => pure true
  unless undeclaredUniverseRejected do
    throw (IO.userError "Undeclared universe scope was not rejected by the strict definition check")
  IO.println "HU_COMPATIBILITY_SEMANTIC_SMOKE forall-rhs-match=1 mismatch=1 malformed-rejection=1 universe-param=1 undeclared-universe-rejection=1"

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
  let some (.defnInfo expected) := env.find? statement |
    throw (IO.userError "Missing unchanged native statement")
  unless mainRoot.levelParams.isEmpty && owner env originalMain == candidateModule &&
      owner env statement == challengeModule do
    throw (IO.userError "Original root universes or module ownership differ")
  writeJson (directory / "original-root-types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("transportedName", toJson originalMain.toString),
    ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr mainRoot.type)),
    ("originalRootProofExpr", toJson (reprStr mainRoot.value)),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size)]
  let mut prerequisites : Array Json := #[]
  for name in #[`HasFDerivAtFilter, `HuArchived.HasFDerivAtFilter,
      `hasFDerivAtFilter_iff_isLittleO, `HuArchived.hasFDerivAtFilter_iff_isLittleO] do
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
    let nativeWrapper := name == `HuDifferentiabilityCompatibility.nativeHecke
    let requiredOriginal := originalMain
    if nativeWrapper then
      unless direct.contains requiredOriginal && axioms.size == 3 do
        throw (IO.userError s!"Wrapper lost its own exact original proof or standard root axiom set: {name}")
    if name == `HuDifferentiabilityCompatibility.hasFDerivAtFilter_iff then
      unless direct.contains `HuArchived.hasFDerivAtFilter_iff_isLittleO &&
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
  IO.println s!"HU_COMPATIBILITY_AUDIT_COMPLETE targets={targets.size} providerIssued=false"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => do
      semanticSmoke
      IO.println "HU_COMPATIBILITY_AUDIT_DRIVER_OK"
  | ["preflight", candidate, challenge, directory] =>
      preflight ⟨candidate⟩ ⟨challenge⟩ ⟨directory⟩
  | ["inspect", candidate, challenge, adapter, directory] =>
      inspect ⟨candidate⟩ ⟨challenge⟩ ⟨adapter⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke, preflight CANDIDATE CHALLENGE DIRECTORY, or inspect CANDIDATE CHALLENGE ADAPTER DIRECTORY")

end HuCompatibilityAudit

def main := HuCompatibilityAudit.main
