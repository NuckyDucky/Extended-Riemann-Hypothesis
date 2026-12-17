/- Rebuild the dependency environment for the original finite-grid proof with
   Lean 4.37. The input stays in its original Lean 4.35 NDJSON format.
   Based on standalone/Rebuild.lean and LeanChecker.checkExport. -/
import Lean.CoreM
import Lean.Replay
import LeanExport.Parse

open Lean

def main (args : List String) : IO Unit := do
  let [source, output] := args | throw <| IO.userError "expected export and output paths"
  if ← System.FilePath.pathExists output then throw <| IO.userError "output already exists"
  let parsed ← IO.FS.withFile source .read fun h => LeanExport.parseStream (.ofHandle h)
  let all := parsed.constMap
  let mut axioms := #[]
  for (_, ci) in all do
    if ci matches .axiomInfo _ then axioms := axioms.push ci.name
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  unless axioms.size == allowed.length && allowed.all axioms.contains do
    throw <| IO.userError s!"unexpected axioms {axioms}"
  IO.println s!"READ_ARCHIVE {all.size} constants"
  (← IO.getStdout).flush
  let generated := [`Quot.mk, `Quot.lift, `Quot.ind]
  let fresh ← mkEmptyEnvironment
  let env ← fresh.toKernelEnv.replay (generated.foldl (init := all) (·.erase ·))
  for n in `Quot :: generated do
    unless (all[n]?).isSome && all[n]? == env.find? n do
      throw <| IO.userError s!"quotient mismatch {n}"
  let some (.thmInfo root) := env.find? `FieldTarget.FiniteGrid.supplied_erh
    | throw <| IO.userError "missing theorem"
  unless root.type == mkConst `ExtendedRiemannHypothesis.Statement do
    throw <| IO.userError "wrong theorem type"
  let cs := env.constants.foldStage2 (fun acc _ c => acc.push c) (#[] : Array ConstantInfo)
  unless cs.size == all.size do
    throw <| IO.userError s!"replayed {cs.size} of {all.size} constants"
  -- Leave the final theorem to the source file compiled by 4.37.
  let cs := cs.filter (·.name != root.name)
  unless cs.size + 1 == all.size do throw <| IO.userError "unexpected root count"
  let data : ModuleData := {
    isModule := false, imports := #[], constNames := cs.map (·.name),
    constants := cs, extraConstNames := #[], entries := #[] }
  saveModuleDataParts `FiniteGridBase #[(output, data)]
  IO.println s!"REBUILT_ERH_BASE {cs.size} constants, zero imports"
