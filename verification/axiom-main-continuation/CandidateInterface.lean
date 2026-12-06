import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Fresh-process inspection of one exact, authenticated transported theorem.
This driver imports no LeanExport parser and never emits an accepted provider.
The independent replay runs separately; an interface match alone is insufficient.
-/

open Lean

namespace AxiomCandidateInterface

private def candidateModule : Name := `AxiomDedekindTransportedCandidate
private def challengeModule : Name := `AxiomDedekindStableChallenge
private def statement : Name := `AxiomDedekindStableChallenge.statement
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

private def exactPath (name : Name) (requested : System.FilePath) : IO Unit := do
  let actual ← IO.FS.realPath (← findOLean name)
  let expected ← IO.FS.realPath requested
  unless actual == expected do
    throw (IO.userError s!"{name} resolves to {actual}, expected {expected}")

private def ownerIs (env : Environment) (name owner : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index => env.allImportedModuleNames[index.toNat]! == owner
  | none => false

private def declarationReport (env : Environment) (name : Name) : Json :=
  match env.find? name with
  | none => Json.mkObj [("name", toJson name.toString), ("present", toJson false)]
  | some info => Json.mkObj [
      ("name", toJson name.toString), ("present", toJson true),
      ("levelParameters", toJson (info.levelParams.map Name.toString)),
      ("typeExpr", toJson (reprStr info.type)),
      ("valueExpr", match info.value? (allowOpaque := true) with
        | some value => toJson (reprStr value)
        | none => Json.null)]

private def inspect (label : String) (candidate challenge directory : System.FilePath) : IO Unit := do
  let originalName ← match label with
    | "main" => pure `DedekindZetaZeroFree.dedekindZeta_ne_zero
    | "quantitative" => pure `DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
    | _ => throw (IO.userError "Expected main or quantitative")
  let targetName := `AxiomMainArchived ++ originalName
  IO.FS.createDirAll directory
  initSearchPath (← findSysroot)
  exactPath candidateModule candidate
  exactPath challengeModule challenge
  let env ← importModules #[{module := challengeModule, importAll := true},
    {module := `Mathlib.Analysis.CStarAlgebra.Classes, importAll := true},
    {module := candidateModule, importAll := true}] {}
  let some (.thmInfo target) := env.find? targetName |
    throw (IO.userError s!"Missing transported theorem: {targetName}")
  let some (.defnInfo expected) := env.find? statement |
    throw (IO.userError s!"Missing exact native statement: {statement}")
  unless target.levelParams.isEmpty && ownerIs env targetName candidateModule &&
      ownerIs env statement challengeModule do
    throw (IO.userError "Unexpected theorem universe parameters or module ownership")
  -- Save useful expression evidence before either potentially expensive gate.
  writeJson (directory / "types.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("privateImportsRequested", toJson true),
    ("importedModuleCount", toJson env.allImportedModuleNames.size),
    ("originalName", toJson originalName.toString),
    ("transportedName", toJson targetName.toString),
    ("expectedStatementName", toJson statement.toString),
    ("transportedTypeExpr", toJson (reprStr target.type)),
    ("expectedExpandedExpr", toJson (reprStr expected.value)),
    ("transportedTypeConstants", toJson (target.type.getUsedConstants.map Name.toString)),
    ("expectedConstants", toJson (expected.value.getUsedConstants.map Name.toString)),
    ("differentiabilityDefinitions", Json.arr <| #[
      `DifferentiableOn, `AxiomMainArchived.DifferentiableOn,
      `DifferentiableWithinAt, `AxiomMainArchived.DifferentiableWithinAt].map
        (declarationReport env))]
  let (axioms, _) ← (Lean.collectAxioms targetName : CoreM (Array Name)).toIO
    {fileName := "CandidateInterface", fileMap := default} {env}
  let axiomsOK := axioms.size == 3 && axioms.all standard.contains
  writeJson (directory / "axioms.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("target", toJson targetName.toString), ("axioms", toJson (axioms.map Name.toString)),
    ("standardAxiomsOnly", toJson axiomsOK)]
  unless axiomsOK do
    throw (IO.userError s!"The original three-axiom gate rejected {targetName}: {axioms}")
  IO.println s!"AXIOM_CONTINUATION_AXIOMS {targetName} {axioms}"
  let (matches, comparison) ← match Kernel.isDefEq env {} target.type (mkConst statement) with
    | .ok result => pure (result, Json.mkObj [
        ("status", toJson (if result then "match" else "mismatch")),
        ("comparisonCompleted", toJson true), ("matches", toJson result)])
    | .error error => pure (false, Json.mkObj [
        ("status", toJson "kernel-comparison-error"),
        ("comparisonCompleted", toJson false), ("matches", Json.null),
        ("error", toJson (← (error.toMessageData {}).toString))])
  writeJson (directory / "comparison.json") <| Json.mkObj [
    ("accepted", toJson false), ("providerIssued", toJson false),
    ("independentReplayCheckedByThisProcess", toJson false),
    ("target", toJson targetName.toString), ("expectedStatement", toJson statement.toString),
    ("standardAxiomsOnly", toJson axiomsOK),
    ("kernelExactComparison", comparison)]
  unless matches do
    throw (IO.userError s!"Exact native interface unresolved for {targetName}; see comparison.json")
  IO.println s!"AXIOM_CONTINUATION_EXACT_TYPE {targetName} {statement}"

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => IO.println "AXIOM_CONTINUATION_DRIVER_OK"
  | ["inspect", label, candidate, challenge, directory] =>
    inspect label ⟨candidate⟩ ⟨challenge⟩ ⟨directory⟩
  | _ => throw (IO.userError "Use smoke or inspect LABEL CANDIDATE_OLEAN CHALLENGE_OLEAN REPORT_DIR")

end AxiomCandidateInterface

def main := AxiomCandidateInterface.main
