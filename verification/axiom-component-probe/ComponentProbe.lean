import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.InstantiateLevelParams

/-!
Bounded diagnostics for the exact saved AxiomMath interface mismatch.
Every expression comes from the authenticated imported candidate or unchanged
native challenge. No theorem is transported, replaced, or promoted here.
-/

open Lean

namespace AxiomComponentProbe

private def candidateModule : Name := `AxiomDedekindTransportedCandidate
private def challengeModule : Name := `AxiomDedekindStableChallenge
private def statement : Name := `AxiomDedekindStableChallenge.statement
private def root : Name := `AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero
private def quantitative : Name :=
  `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
private def maxDefinitionPairs : Nat := 7
private def maxDependencyDepth : Nat := 2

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

private def declarationReport (env : Environment) (name : Name) : Json :=
  match env.find? name with
  | none => Json.mkObj [("name", toJson name.toString), ("present", toJson false)]
  | some info => Json.mkObj [
      ("name", toJson name.toString), ("present", toJson true),
      ("owner", toJson (owner env name).toString),
      ("levelParameters", toJson (info.levelParams.map Name.toString)),
      ("typeExpr", toJson (reprStr info.type)),
      ("valueExpr", match info.value? (allowOpaque := true) with
        | some value => toJson (reprStr value)
        | none => Json.null)]

private def isDefinition (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo _ | .opaqueInfo _ => !info.isUnsafe && !info.isPartial
  | _ => false

private def unarchive : Name → Option Name
  | .str .anonymous "AxiomMainArchived" => some .anonymous
  | .str parentName field => (unarchive parentName).map fun n => .str n field
  | .num parentName index => (unarchive parentName).map fun n => .num n index
  | _ => none

private partial def applications (wanted : Name) (expr : Expr) : Array Expr :=
  if expr.getAppFn.isConstOf wanted then #[expr] else
  match expr with
  | .app f a => applications wanted f ++ applications wanted a
  | .lam _ type body _ | .forallE _ type body _ =>
      applications wanted type ++ applications wanted body
  | .letE _ type value body _ =>
      applications wanted type ++ applications wanted value ++ applications wanted body
  | .mdata _ value | .proj _ _ value => applications wanted value
  | _ => #[]

private partial def topologySlots (type : Expr) (index : Nat := 0) : Array Nat :=
  match type with
  | .forallE _ domain body _ =>
      let here := if domain.getAppFn.isConstOf `TopologicalSpace then #[index] else #[]
      here ++ topologySlots body (index + 1)
  | _ => #[]

private structure Comparison where
  category : String
  label : String
  levelParams : List Name
  left : Expr
  right : Expr
  origin : Json

private def comparisonJson (index : Nat) (item : Comparison) : Json := Json.mkObj [
  ("index", toJson index), ("category", toJson item.category),
  ("label", toJson item.label),
  ("levelParameters", toJson (item.levelParams.map Name.toString)),
  ("leftExpr", toJson (reprStr item.left)),
  ("rightExpr", toJson (reprStr item.right)), ("origin", item.origin)]

private def topologyComparisons (env : Environment) (transported native : Expr) :
    IO (Array Comparison) := do
  let archivedName := `AxiomMainArchived.DifferentiableOn
  let nativeName := `DifferentiableOn
  let leftApplications := applications archivedName transported
  let rightApplications := applications nativeName native
  unless leftApplications.size == 1 && rightApplications.size == 1 do
    throw (IO.userError "Expected exactly one DifferentiableOn application in each recorded root type")
  let some leftDecl := env.find? archivedName | throw (IO.userError "Missing archived differentiability")
  let some rightDecl := env.find? nativeName | throw (IO.userError "Missing native differentiability")
  let slots := topologySlots leftDecl.type
  unless slots.size == 2 && slots == topologySlots rightDecl.type do
    throw (IO.userError "The actual differentiability signatures do not have the same two topology slots")
  let leftArgs := leftApplications[0]!.getAppArgs
  let rightArgs := rightApplications[0]!.getAppArgs
  unless leftArgs.size == rightArgs.size do
    throw (IO.userError "The actual differentiability applications have different arities")
  let mut result : Array Comparison := #[]
  for slot in slots do
    let some left := leftArgs[slot]? | throw (IO.userError "Missing actual candidate topology argument")
    let some right := rightArgs[slot]? | throw (IO.userError "Missing actual native topology argument")
    unless !left.hasLooseBVars && !right.hasLooseBVars do
      throw (IO.userError "A topology argument contains bound variables; no guessed closing substitution is allowed")
    result := result.push {
      category := "actual-root-topology", label := s!"DifferentiableOn.argument[{slot}]",
      levelParams := [], left, right,
      origin := Json.mkObj [
        ("extractedDirectlyFromRootTypes", toJson true),
        ("candidateHead", toJson archivedName.toString), ("nativeHead", toJson nativeName.toString),
        ("argumentIndex", toJson slot), ("argumentCount", toJson leftArgs.size)] }
  return result

private def definitionComparisons (env : Environment) : IO (Array Comparison × Json) := do
  let mut names : Array Name := #[`DifferentiableOn, `DifferentiableWithinAt, `HasFDerivWithinAt]
  let mut seen : NameSet := .ofList names.toList
  let mut frontier : Array (Name × Nat) := #[(`HasFDerivWithinAt, 0)]
  let mut scanned := 0
  let mut omitted : Array Json := #[]
  while scanned < frontier.size do
    let (name, depth) := frontier[scanned]!
    scanned := scanned + 1
    let some archived := env.find? (`AxiomMainArchived ++ name) |
      throw (IO.userError s!"Missing archived prerequisite {name}")
    let valueDeps := match archived.value? (allowOpaque := true) with
      | some value => value.getUsedConstants
      | none => #[]
    let deps := archived.type.getUsedConstants ++ valueDeps
    for dependency in deps do
      if let some native := unarchive dependency then
        if !seen.contains native then
          seen := seen.insert native
          match env.find? dependency, env.find? native with
          | some left, some right =>
            if isDefinition left && isDefinition right then
              if depth < maxDependencyDepth && names.size < maxDefinitionPairs then
                names := names.push native
                frontier := frontier.push (native, depth + 1)
              else
                omitted := omitted.push <| Json.mkObj [
                  ("name", toJson native.toString), ("parent", toJson name.toString),
                  ("reason", toJson "explicit dependency-depth or definition-count bound")]
            else
              omitted := omitted.push <| Json.mkObj [
                ("name", toJson native.toString), ("parent", toJson name.toString),
                ("reason", toJson "not a pair of safe total definition/opaque bodies")]
          | _, _ =>
            omitted := omitted.push <| Json.mkObj [
              ("name", toJson native.toString), ("parent", toJson name.toString),
              ("reason", toJson "native or archived prerequisite unavailable")]
  let mut result : Array Comparison := #[]
  let mut declarations : Array Json := #[]
  for name in names do
    let archivedName := `AxiomMainArchived ++ name
    let some left := env.find? archivedName | throw (IO.userError s!"Missing {archivedName}")
    let some right := env.find? name | throw (IO.userError s!"Missing {name}")
    unless owner env archivedName == candidateModule && owner env name != candidateModule &&
        isDefinition left && isDefinition right do
      throw (IO.userError s!"Unexpected declaration owner, safety, or kind for {name}")
    declarations := declarations ++ #[declarationReport env archivedName, declarationReport env name]
    if left.levelParams.length != right.levelParams.length then
      omitted := omitted.push <| Json.mkObj [
        ("name", toJson name.toString), ("reason", toJson "different universe-parameter arities")]
    else
      let levels := right.levelParams.map Level.param
      let origin := Json.mkObj [
        ("candidateDeclaration", toJson archivedName.toString),
        ("nativeDeclaration", toJson name.toString),
        ("universeAlignment", toJson "same positional arguments, with native parameter names")]
      result := result.push {
        category := "definition-type", label := name.toString, levelParams := right.levelParams,
        left := left.type.instantiateLevelParams left.levelParams levels, right := right.type, origin }
      let some leftValue := left.value? (allowOpaque := true) | throw (IO.userError "Missing archived definition body")
      let some rightValue := right.value? (allowOpaque := true) | throw (IO.userError "Missing native definition body")
      result := result.push {
        category := "definition-value", label := name.toString, levelParams := right.levelParams,
        left := leftValue.instantiateLevelParams left.levelParams levels, right := rightValue, origin }
  return (result, Json.mkObj [
    ("definitionNames", toJson (names.map Name.toString)),
    ("maxDefinitionPairs", toJson maxDefinitionPairs), ("maxDependencyDepth", toJson maxDependencyDepth),
    ("completeTransitiveGraphClaimed", toJson false),
    ("declarations", Json.arr declarations), ("omittedPrerequisites", Json.arr omitted)])

private def load (candidate challenge directory : System.FilePath) :
    IO (Environment × Array Comparison × Json) := do
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  exactPath candidateModule candidate
  exactPath challengeModule challenge
  let env ← importModules #[{module := challengeModule, importAll := true},
    {module := `Mathlib.Analysis.CStarAlgebra.Classes, importAll := true},
    {module := candidateModule, importAll := true}] {}
  let some (.thmInfo target) := env.find? root | throw (IO.userError "Missing actual candidate root")
  let some (.thmInfo quantitativeTarget) := env.find? quantitative |
    throw (IO.userError "Missing actual quantitative candidate root")
  let some (.defnInfo expected) := env.find? statement | throw (IO.userError "Missing unchanged native statement")
  unless target.levelParams.isEmpty && quantitativeTarget.levelParams.isEmpty &&
      target.type == quantitativeTarget.type && owner env root == candidateModule &&
      owner env quantitative == candidateModule && owner env statement == challengeModule do
    throw (IO.userError "The exact root types or module ownership differ from the inspected mismatch")
  writeJson (directory / "root-types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("transportedName", toJson root.toString), ("quantitativeName", toJson quantitative.toString),
    ("rootTypesIdentical", toJson true), ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr target.type)),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size)]
  let topologies ← topologyComparisons env target.type expected.value
  let (definitions, report) ← definitionComparisons env
  return (env, topologies ++ definitions, report)

private def kernelComparison (env : Environment) (item : Comparison) : IO Json := do
  match Kernel.isDefEq env {} item.left item.right with
  | .ok result => return Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)]
  | .error error => return Json.mkObj [
      ("status", toJson "kernel-comparison-error"), ("comparisonCompleted", toJson false),
      ("matches", Json.null), ("error", toJson (← (error.toMessageData {}).toString))]

private def checkedEquality (env : Environment) (item : Comparison) : IO Json := do
  -- A fresh theorem declaration checks the proposed equality, including both
  -- expression types, directly in the kernel. This is not a provider object.
  let leftType ← match Kernel.check env {} item.left with
    | .ok type => pure type
    | .error error => throw (IO.userError (← (error.toMessageData {}).toString))
  let leftSort ← match Kernel.check env {} leftType with
    | .ok type => pure type
    | .error error => throw (IO.userError (← (error.toMessageData {}).toString))
  let sort ← match Kernel.whnf env {} leftSort with
    | .ok type => pure type
    | .error error => throw (IO.userError (← (error.toMessageData {}).toString))
  let .sort level := sort | throw (IO.userError "Equality witness type does not inhabit a sort")
  let equality := mkAppN (mkConst `Eq [level]) #[leftType, item.left, item.right]
  let proof := mkAppN (mkConst `Eq.refl [level]) #[leftType, item.left]
  let name := `AxiomComponentProbeWitness.componentEquality
  let declaration := Declaration.thmDecl {
    name, levelParams := item.levelParams, type := equality, value := proof }
  match env.addDeclCore 2000000 65536 declaration none (doCheck := true) with
  | .error error => return Json.mkObj [
      ("status", toJson "kernel-witness-error"), ("kernelChecked", toJson false),
      ("proposedTypeExpr", toJson (reprStr equality)), ("proposedProofExpr", toJson (reprStr proof)),
      ("error", toJson (← (error.toMessageData {}).toString))]
  | .ok checked =>
    let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
      {fileName := "ComponentProbe", fileMap := default} {env := checked}
    return Json.mkObj [
      ("status", toJson "kernel-checked-equality"), ("kernelChecked", toJson true),
      ("declaration", toJson name.toString),
      ("levelParameters", toJson (item.levelParams.map Name.toString)),
      ("typeExpr", toJson (reprStr equality)), ("proofExpr", toJson (reprStr proof)),
      ("axioms", toJson (axioms.map Name.toString)),
      ("standardAxiomsOnly", toJson (axioms.all standard.contains)),
      ("exportedProviderObject", toJson false)]

private def run (mode selector : String) (candidate challenge directory : System.FilePath) : IO Unit := do
  let (env, comparisons, definitions) ← load candidate challenge directory
  if mode == "discover" then
    let mut targets : Array Json := #[]
    for name in #[root, quantitative] do
      let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
        {fileName := "ComponentProbe", fileMap := default} {env}
      unless axioms.size == 3 && axioms.all standard.contains do
        throw (IO.userError s!"The original candidate axiom gate rejected {name}: {axioms}")
      targets := targets.push <| Json.mkObj [
        ("name", toJson name.toString), ("axioms", toJson (axioms.map Name.toString))]
    writeJson (directory / "plan.json") <| Json.mkObj [
      ("accepted", toJson false), ("providerIssued", toJson false),
      ("candidateAxiomReports", Json.arr targets), ("definitionInspection", definitions),
      ("comparisons", Json.arr <| comparisons.mapIdx comparisonJson)]
    IO.println s!"AXIOM_COMPONENT_PLAN comparisons={comparisons.size} accepted=false"
  else
    let some index := selector.toNat? | throw (IO.userError "Expected a comparison index")
    let some item := comparisons[index]? | throw (IO.userError "Comparison index is outside the discovered plan")
    writeJson (directory / "input.json") (comparisonJson index item)
    let result ← if mode == "compare" then kernelComparison env item else if mode == "witness" then
      checkedEquality env item else throw (IO.userError "Expected discover, compare, or witness")
    writeJson (directory / "result.json") <| Json.mkObj [
      ("accepted", toJson false), ("providerIssued", toJson false),
      ("fullNativeInterfaceProved", toJson false), ("independentReplayPerformed", toJson false),
      ("index", toJson index), ("mode", toJson mode), ("result", result)]
    IO.println s!"AXIOM_COMPONENT_RESULT index={index} mode={mode} accepted=false"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => IO.println "AXIOM_COMPONENT_DRIVER_OK"
  | [mode, selector, candidate, challenge, directory] =>
      run mode selector ⟨candidate⟩ ⟨challenge⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke, or MODE INDEX CANDIDATE_OLEAN CHALLENGE_OLEAN DIRECTORY")

end AxiomComponentProbe

def main := AxiomComponentProbe.main
