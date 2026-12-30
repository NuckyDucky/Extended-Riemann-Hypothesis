import Lean
import Mathlib.NumberTheory.LSeries.RiemannZeta
open Lean Elab Command in
def CheckedWalk.walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do todo := todo.push c
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do todo := todo.push c
      if let .inductInfo ii := ci then
        for c in ii.ctors do todo := todo.push c
  return seen

def CheckedWalk.forbidden : List String :=
  ["Transcendence.Tensor", "ExtendedRiemannHypothesis.Activation",
   "ExtendedRiemannHypothesis.Price", "ExtendedRiemannHypothesis.TensorRate",
   "Reflection.Mirror", "SpectralPrice", "Recovery", "Rooted", "AxisBarrier",
   "AxisMirror", "AxisRecurring", "AxisGrowth", "GreenGridMatrix", "matrix_obstruction",
   "DerivedComparisonERH", "field_rh", "RiemannHypothesis"]


open Lean Elab Command in
def auditRoots (roots : Array Name) (stem : String) : CommandElabM Unit := do
  let env ← getEnv
  let mut lines := #[]
  let mut rows := #["theorem\tconstants\tproject\tforbidden\taxioms"]
  for root in roots do
    unless (env.find? root).any (·.isTheorem) do throwError "missing theorem {root}"
    let used := (CheckedWalk.walk env #[root]).toList
    let mut count := 0
    let mut hits := #[]
    let mut ax := #[]
    for n in used do
      let modName := match env.getModuleIdxFor? n with
        | some i => toString (env.header.moduleNames[i.toNat]!)
        | none => "(local)"
      let stripped := (toString n).replace "ExtendedRiemannHypothesis" "ERH_NS"
      if CheckedWalk.forbidden.any (fun f => stripped.contains f) || n == `RiemannHypothesis then
        hits := hits.push n
      if let some (.axiomInfo _) := env.find? n then ax := ax.push n
      unless ["Mathlib","Init","Lean","Std","Batteries","Aesop","Qq","Plausible"].any
          (fun s => modName.startsWith s) do
        count := count + 1
        lines := lines.push s!"{root}\t{modName}\t{n}"
    unless hits.isEmpty && ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
      throwError "unexpected dependency {root}: {hits} {ax}"
    rows := rows.push s!"{root}\t{used.length}\t{count}\t{hits.size}\t{ax}"
  IO.FS.writeFile (stem ++ "-deps.tsv") (String.intercalate "\n" lines.toList)
  IO.FS.writeFile (stem ++ "-audit.tsv") (String.intercalate "\n" rows.toList)
  logInfo m!"Checked {roots.size} roots"
