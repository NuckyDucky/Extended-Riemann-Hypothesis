/- Rebuild one LeanLink input from checked proof terms. No project imports.
   Quotient handling follows Lean 4.35.0's LeanChecker.checkExport. -/
import Lean.CoreM
import Lean.Replay
import LeanExport.Parse

open Lean

def main (args : List String) : IO Unit := do
  let [source, output] := args | throw <| IO.userError "expected export and output paths"
  if ← System.FilePath.pathExists output then throw <| IO.userError "output already exists"
  let parsed ← IO.FS.withFile source .read fun h => LeanExport.parseStream (.ofHandle h)
  let all := parsed.constMap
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
  let data : ModuleData := {
    isModule := false, imports := #[], constNames := cs.map (·.name),
    constants := cs, extraConstNames := #[], entries := #[] }
  saveModuleData output `FiniteGridERH data
  IO.println s!"REBUILT_ERH_MODULE {cs.size} constants, zero imports"
