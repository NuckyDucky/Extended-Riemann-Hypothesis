import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.InstantiateLevelParams

/-!
Bounded diagnostics for the exact saved Hu interface mismatch.
Every expression comes from the authenticated imported candidate or unchanged
native challenge. No theorem is transported, replaced, or promoted here.
-/

open Lean

namespace HuDeclarationProbe

private def candidateModule : Name := `HuTransportedCandidate
private def challengeModule : Name := `HeckeStableChallenge
private def statement : Name := `HeckeSevenEighths.heckeL_zeroFreeStatement
private def root : Name := `HuArchived.HeckeSevenEighths.heckeL_zeroFree
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
private def requestedNames : Array Name :=
  #[`DifferentiableOn, `DifferentiableWithinAt, `HasFDerivWithinAt, `HasFDerivAtFilter]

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

private def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def declarationReport (env : Environment) (name : Name) : Json :=
  match env.find? name with
  | none => Json.mkObj [("name", toJson name.toString), ("present", toJson false)]
  | some info => Json.mkObj [
      ("name", toJson name.toString), ("present", toJson true),
      ("owner", toJson (owner env name).toString), ("kind", toJson (constantKind info)),
      ("isUnsafe", toJson info.isUnsafe), ("isPartial", toJson info.isPartial),
      ("levelParameters", toJson (info.levelParams.map Name.toString)),
      ("typeExpr", toJson (reprStr info.type)),
      ("typeConstants", toJson (info.type.getUsedConstants.map Name.toString)),
      ("valueExpr", match info.value? (allowOpaque := true) with
        | some value => toJson (reprStr value)
        | none => Json.null),
      ("valueConstants", match info.value? (allowOpaque := true) with
        | some value => toJson (value.getUsedConstants.map Name.toString)
        | none => Json.null),
      ("constructors", match info with
        | .inductInfo value => toJson (value.ctors.map Name.toString)
        | _ => Json.null),
      ("kindData", match info with
        | .inductInfo value => Json.mkObj [
          ("numParams", toJson value.numParams), ("numIndices", toJson value.numIndices),
          ("all", toJson (value.all.map Name.toString)), ("numNested", toJson value.numNested),
          ("isRec", toJson value.isRec), ("isReflexive", toJson value.isReflexive)]
        | .ctorInfo value => Json.mkObj [
          ("induct", toJson value.induct.toString), ("constructorIndex", toJson value.cidx),
          ("numParams", toJson value.numParams), ("numFields", toJson value.numFields)]
        | .recInfo value => Json.mkObj [
          ("all", toJson (value.all.map Name.toString)),
          ("numParams", toJson value.numParams), ("numIndices", toJson value.numIndices),
          ("numMotives", toJson value.numMotives), ("numMinors", toJson value.numMinors),
          ("supportsKReduction", toJson value.k)]
        | _ => Json.null),
      ("recursorRules", match info with
        | .recInfo value => toJson (value.rules.map fun rule => Json.mkObj [
          ("constructor", toJson rule.ctor.toString), ("numFields", toJson rule.nfields),
          ("rhsExpr", toJson (reprStr rule.rhs))])
        | _ => Json.null)]

private def declarationFamily (env : Environment) (name : Name) : Array Json := Id.run do
  let mut result := #[declarationReport env name]
  if let some (.inductInfo info) := env.find? name then
    for ctor in info.ctors do
      result := result.push (declarationReport env ctor)
    -- This is a lookup in the actual imported environment, not a fabricated recursor.
    result := result.push (declarationReport env (.str name "rec"))
  return result

private def isDefinition (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo _ | .opaqueInfo _ => !info.isUnsafe && !info.isPartial
  | _ => false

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
  let archivedName := `HuArchived.DifferentiableOn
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
  let mut result : Array Comparison := #[]
  let mut declarations : Array Json := #[]
  let mut omitted : Array Json := #[]
  for name in requestedNames do
    let archivedName := `HuArchived ++ name
    -- Every requested declaration is recorded before its kind can exclude a body comparison.
    declarations := declarations ++ declarationFamily env archivedName ++ declarationFamily env name
    let some left := env.find? archivedName | throw (IO.userError s!"Missing {archivedName}")
    let some right := env.find? name | throw (IO.userError s!"Missing {name}")
    unless owner env archivedName == candidateModule && owner env name != candidateModule do
      throw (IO.userError s!"Unexpected declaration owner for {name}")
    if left.levelParams.length != right.levelParams.length then
      omitted := omitted.push <| Json.mkObj [
        ("name", toJson name.toString), ("leftKind", toJson (constantKind left)),
        ("rightKind", toJson (constantKind right)), ("reason", toJson "different universe-parameter arities")]
    else
      let levels := right.levelParams.map Level.param
      let origin := Json.mkObj [
        ("candidateDeclaration", toJson archivedName.toString),
        ("nativeDeclaration", toJson name.toString),
        ("candidateKind", toJson (constantKind left)), ("nativeKind", toJson (constantKind right)),
        ("universeAlignment", toJson "same positional arguments, with native parameter names")]
      result := result.push {
        category := "declaration-type", label := name.toString, levelParams := right.levelParams,
        left := left.type.instantiateLevelParams left.levelParams levels, right := right.type, origin }
      if isDefinition left && isDefinition right then
        let some leftValue := left.value? (allowOpaque := true) | throw (IO.userError "Missing archived definition body")
        let some rightValue := right.value? (allowOpaque := true) | throw (IO.userError "Missing native definition body")
        result := result.push {
          category := "definition-value", label := name.toString, levelParams := right.levelParams,
          left := leftValue.instantiateLevelParams left.levelParams levels, right := rightValue, origin }
      else
        omitted := omitted.push <| Json.mkObj [
          ("name", toJson name.toString), ("leftKind", toJson (constantKind left)),
          ("rightKind", toJson (constantKind right)),
          ("reason", toJson "body comparison requires two safe total definitions or opaque declarations; actual declaration and family retained")]
  return (result, Json.mkObj [
    ("requestedNames", toJson (requestedNames.map Name.toString)),
    ("completeTransitiveGraphClaimed", toJson false),
    ("declarations", Json.arr declarations), ("omittedComparisons", Json.arr omitted)])

private def load (candidate challenge directory : System.FilePath) :
    IO (Environment × Array Comparison × Json) := do
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  exactPath candidateModule candidate
  exactPath challengeModule challenge
  let env ← importModules #[{module := challengeModule, importAll := true},
    {module := candidateModule, importAll := true}] {}
  let some (.thmInfo target) := env.find? root | throw (IO.userError "Missing actual candidate root")
  let some (.defnInfo expected) := env.find? statement | throw (IO.userError "Missing unchanged native statement")
  unless target.levelParams.isEmpty && owner env root == candidateModule &&
      owner env statement == challengeModule do
    throw (IO.userError "The root or native statement ownership differs from the inspected mismatch")
  writeJson (directory / "root-types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("transportedName", toJson root.toString), ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr target.type)),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size)]
  let mut earlyDeclarations : Array Json := #[]
  for name in requestedNames do
    earlyDeclarations := earlyDeclarations ++ declarationFamily env (`HuArchived ++ name) ++ declarationFamily env name
  writeJson (directory / "declarations.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("declarations", Json.arr earlyDeclarations)]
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
  let name := `HuDeclarationProbeWitness.componentEquality
  let declaration := Declaration.thmDecl {
    name, levelParams := item.levelParams, type := equality, value := proof }
  match env.addDeclCore 2000000 65536 declaration none (doCheck := true) with
  | .error error => return Json.mkObj [
      ("status", toJson "kernel-witness-error"), ("kernelChecked", toJson false),
      ("proposedTypeExpr", toJson (reprStr equality)), ("proposedProofExpr", toJson (reprStr proof)),
      ("error", toJson (← (error.toMessageData {}).toString))]
  | .ok checked =>
    let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
      {fileName := "DeclarationProbe", fileMap := default} {env := checked}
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
    for name in #[root] do
      let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
        {fileName := "DeclarationProbe", fileMap := default} {env}
      unless axioms.size == 3 && axioms.all standard.contains do
        throw (IO.userError s!"The original candidate axiom gate rejected {name}: {axioms}")
      targets := targets.push <| Json.mkObj [
        ("name", toJson name.toString), ("axioms", toJson (axioms.map Name.toString))]
    writeJson (directory / "plan.json") <| Json.mkObj [
      ("accepted", toJson false), ("providerIssued", toJson false),
      ("candidateAxiomReports", Json.arr targets), ("declarationInspection", definitions),
      ("comparisons", Json.arr <| comparisons.mapIdx comparisonJson)]
    IO.println s!"HU_DECLARATION_PLAN comparisons={comparisons.size} accepted=false"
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
    IO.println s!"HU_DECLARATION_RESULT index={index} mode={mode} accepted=false"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => do
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Init, importAll := true}] {}
    for (name, expected) in #[(`Nat, "inductive"), (`Nat.zero, "constructor"), (`Nat.rec, "recursor")] do
      let some info := env.find? name | throw (IO.userError s!"Missing smoke declaration {name}")
      unless constantKind info == expected do
        throw (IO.userError s!"Incorrect actual declaration kind for {name}")
      let _ := declarationFamily env name
    IO.println "HU_DECLARATION_KIND_SMOKE inductive=1 constructor=1 recursor=1"
    IO.println "HU_DECLARATION_DRIVER_OK"
  | [mode, selector, candidate, challenge, directory] =>
      run mode selector ⟨candidate⟩ ⟨challenge⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke, or MODE INDEX CANDIDATE_OLEAN CHALLENGE_OLEAN DIRECTORY")

end HuDeclarationProbe

def main := HuDeclarationProbe.main
