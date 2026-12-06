import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.InstantiateLevelParams

/-!
Kind-aware inspection of the next actual AxiomMath prerequisite.
The earlier eight component comparisons are not repeated.
Every expression comes from the authenticated imported candidate or unchanged
native challenge. No theorem is transported, replaced, or promoted here.
-/

open Lean

namespace AxiomFrontierProbe

private def candidateModule : Name := `AxiomDedekindTransportedCandidate
private def challengeModule : Name := `AxiomDedekindStableChallenge
private def statement : Name := `AxiomDedekindStableChallenge.statement
private def root : Name := `AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero
private def quantitative : Name :=
  `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
private def frontier : Name := `HasFDerivAtFilter
private def maxRecordedDeclarations : Nat := 32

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

private def kindDetails : ConstantInfo → Json
  | .inductInfo info => Json.mkObj [
      ("numParams", toJson info.numParams), ("numIndices", toJson info.numIndices),
      ("all", toJson (info.all.map Name.toString)),
      ("constructors", toJson (info.ctors.map Name.toString)),
      ("numNested", toJson info.numNested), ("isRec", toJson info.isRec),
      ("isReflexive", toJson info.isReflexive)]
  | .ctorInfo info => Json.mkObj [
      ("inductive", toJson info.induct.toString), ("constructorIndex", toJson info.cidx),
      ("numParams", toJson info.numParams), ("numFields", toJson info.numFields)]
  | .recInfo info => Json.mkObj [
      ("all", toJson (info.all.map Name.toString)),
      ("numParams", toJson info.numParams), ("numIndices", toJson info.numIndices),
      ("numMotives", toJson info.numMotives), ("numMinors", toJson info.numMinors),
      ("k", toJson info.k),
      ("rules", toJson (info.rules.map fun rule => Json.mkObj [
        ("constructor", toJson rule.ctor.toString), ("numFields", toJson rule.nfields),
        ("rhsExpr", toJson (reprStr rule.rhs)),
        ("rhsConstants", toJson (rule.rhs.getUsedConstants.map Name.toString))]))]
  | _ => Json.null

private def declarationReport (env : Environment) (name : Name) : Json :=
  match env.find? name with
  | none => Json.mkObj [("name", toJson name.toString), ("present", toJson false)]
  | some info => Json.mkObj [
      ("name", toJson name.toString), ("present", toJson true),
      ("owner", toJson (owner env name).toString),
      ("kind", toJson (constantKind info)),
      ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial),
      ("levelParameters", toJson (info.levelParams.map Name.toString)),
      ("typeExpr", toJson (reprStr info.type)),
      ("typeConstants", toJson (info.type.getUsedConstants.map Name.toString)),
      ("valueExpr", match info.value? (allowOpaque := true) with
        | some value => toJson (reprStr value)
        | none => Json.null),
      ("valueConstants", toJson (match info.value? (allowOpaque := true) with
        | some value => value.getUsedConstants.map Name.toString
        | none => #[])),
      ("kindDetails", kindDetails info)]

private def isDefinition (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo _ | .opaqueInfo _ => !info.isUnsafe && !info.isPartial
  | _ => false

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

private def inspectFrontier (env : Environment) : IO (Array Comparison × Json) := do
  let archivedName := `AxiomMainArchived ++ frontier
  let nativeName := frontier
  let some left := env.find? archivedName | throw (IO.userError "Actual archived HasFDerivAtFilter is absent")
  let some right := env.find? nativeName | throw (IO.userError "Actual native HasFDerivAtFilter is absent")
  unless owner env archivedName == candidateModule && owner env nativeName != candidateModule do
    throw (IO.userError "Frontier declarations have unexpected module ownership")
  -- Record actual constructors from ConstantInfo, never infer them from spelling.
  -- Named recursors and the known native API theorems are recorded even if absent.
  let apiNames := #[frontier, `HasFDerivAtFilter.rec,
    `HasFDerivAtFilter.isLittleOTVS, `HasFDerivAtFilter.isLittleO,
    `HasFDerivAtFilter.of_isLittleO, `hasFDerivAtFilter_iff_isLittleOTVS,
    `hasFDerivAtFilter_iff_isLittleO]
  let mut names : Array Name := #[]
  let mut seen : NameSet := {}
  for native in apiNames do
    for name in #[`AxiomMainArchived ++ native, native] do
      unless seen.contains name do
        seen := seen.insert name
        names := names.push name
  for name in #[archivedName, nativeName] do
    if let some (.inductInfo info) := env.find? name then
      for ctorName in info.ctors do
        unless seen.contains ctorName do
          seen := seen.insert ctorName
          names := names.push ctorName
  unless names.size <= maxRecordedDeclarations do
    throw (IO.userError "Actual frontier constructor family exceeded the explicit inspection bound")
  let declarations := names.map (declarationReport env)
  let mut comparisons : Array Comparison := #[]
  let mut omitted : Array Json := #[]
  if left.levelParams.length != right.levelParams.length then
    omitted := omitted.push <| Json.mkObj [
      ("category", toJson "frontier-comparisons"),
      ("reason", toJson "different universe-parameter arities")]
  else
    let levels := right.levelParams.map Level.param
    let origin := Json.mkObj [
      ("candidateDeclaration", toJson archivedName.toString),
      ("nativeDeclaration", toJson nativeName.toString),
      ("candidateKind", toJson (constantKind left)), ("nativeKind", toJson (constantKind right)),
      ("universeAlignment", toJson "same positional arguments, with native parameter names")]
    comparisons := comparisons.push {
      category := "frontier-type", label := frontier.toString, levelParams := right.levelParams,
      left := left.type.instantiateLevelParams left.levelParams levels, right := right.type, origin }
    -- This compares the actual constants at matched universe arguments. A
    -- mismatch is diagnostic only and does not rule out propositional equivalence.
    comparisons := comparisons.push {
      category := "frontier-constant", label := frontier.toString, levelParams := right.levelParams,
      left := mkConst archivedName levels, right := mkConst nativeName levels, origin }
    if isDefinition left && isDefinition right then
      let some leftValue := left.value? (allowOpaque := true) | throw (IO.userError "Missing archived definition body")
      let some rightValue := right.value? (allowOpaque := true) | throw (IO.userError "Missing native definition body")
      comparisons := comparisons.push {
        category := "frontier-value", label := frontier.toString, levelParams := right.levelParams,
        left := leftValue.instantiateLevelParams left.levelParams levels, right := rightValue, origin }
    else
      omitted := omitted.push <| Json.mkObj [
        ("category", toJson "frontier-value"),
        ("reason", toJson "body comparison requires two safe total definition/opaque values"),
        ("candidateKind", toJson (constantKind left)), ("nativeKind", toJson (constantKind right))]
  return (comparisons, Json.mkObj [
    ("frontierName", toJson frontier.toString),
    ("candidateKind", toJson (constantKind left)), ("nativeKind", toJson (constantKind right)),
    ("completeTransitiveGraphClaimed", toJson false),
    ("maxRecordedDeclarations", toJson maxRecordedDeclarations),
    ("actualDeclarationNames", toJson (names.map Name.toString)),
    ("declarations", Json.arr declarations),
    ("omittedComparisons", Json.arr omitted)])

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
  let (comparisons, report) ← inspectFrontier env
  return (env, comparisons, report)

private def kernelComparison (env : Environment) (item : Comparison) : IO Json := do
  match Kernel.isDefEq env {} item.left item.right with
  | .ok result => return Json.mkObj [
      ("status", toJson (if result then "match" else "mismatch")),
      ("comparisonCompleted", toJson true), ("matches", toJson result)]
  | .error error => return Json.mkObj [
      ("status", toJson "kernel-comparison-error"), ("comparisonCompleted", toJson false),
      ("matches", Json.null), ("error", toJson (← (error.toMessageData {}).toString))]

private def run (mode selector : String) (candidate challenge directory : System.FilePath) : IO Unit := do
  let (env, comparisons, frontierReport) ← load candidate challenge directory
  if mode == "discover" then
    let mut targets : Array Json := #[]
    for name in #[root, quantitative] do
      let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
        {fileName := "FrontierProbe", fileMap := default} {env}
      unless axioms.size == 3 && axioms.all standard.contains do
        throw (IO.userError s!"The original candidate axiom gate rejected {name}: {axioms}")
      targets := targets.push <| Json.mkObj [
        ("name", toJson name.toString), ("axioms", toJson (axioms.map Name.toString))]
    writeJson (directory / "plan.json") <| Json.mkObj [
      ("accepted", toJson false), ("providerIssued", toJson false),
      ("candidateAxiomReports", Json.arr targets), ("frontierInspection", frontierReport),
      ("comparisons", Json.arr <| comparisons.mapIdx comparisonJson)]
    IO.println s!"AXIOM_FRONTIER_PLAN comparisons={comparisons.size} accepted=false"
  else
    let some index := selector.toNat? | throw (IO.userError "Expected a comparison index")
    let some item := comparisons[index]? | throw (IO.userError "Comparison index is outside the discovered plan")
    writeJson (directory / "input.json") (comparisonJson index item)
    unless mode == "compare" do throw (IO.userError "Expected discover or compare")
    let result ← kernelComparison env item
    writeJson (directory / "result.json") <| Json.mkObj [
      ("accepted", toJson false), ("providerIssued", toJson false),
      ("fullNativeInterfaceProved", toJson false), ("independentReplayPerformed", toJson false),
      ("index", toJson index), ("mode", toJson mode), ("result", result)]
    IO.println s!"AXIOM_FRONTIER_RESULT index={index} mode={mode} accepted=false"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => do
      initSearchPath (← findSysroot)
      let env ← importModules #[{module := `Init, importAll := true}] {}
      for (name, expectedKind) in #[(`True, "inductive"), (`True.intro, "constructor"),
          (`True.rec, "recursor"), (`id, "definition")] do
        let some info := env.find? name | throw (IO.userError s!"Missing smoke declaration {name}")
        unless constantKind info == expectedKind do
          throw (IO.userError s!"Unexpected smoke declaration kind for {name}")
        IO.println (declarationReport env name).compress
      IO.println "AXIOM_FRONTIER_DRIVER_OK"
  | [mode, selector, candidate, challenge, directory] =>
      run mode selector ⟨candidate⟩ ⟨challenge⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke, or MODE INDEX CANDIDATE_OLEAN CHALLENGE_OLEAN DIRECTORY")

end AxiomFrontierProbe

def main := AxiomFrontierProbe.main

