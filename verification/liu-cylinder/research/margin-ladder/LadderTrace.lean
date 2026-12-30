import GreenGridExact
import GreenGridScale

/-!
# Declaration walk for the forward rung

Private research file, 23 December 2026. Collects every constant reachable
from the three ingredients of `LadderLink.margin_clear` through types,
values and constructors. It writes the project and OpenAI names to
`LadderTrace-names.txt` and prints a summary, including names matching the
forbidden list of `route-a-audit/replay_translation.py`.
-/

open Lean Elab Command

def walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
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

def forbidden : List String :=
  ["Transcendence.Tensor", "ExtendedRiemannHypothesis.Activation",
   "ExtendedRiemannHypothesis.Price", "ExtendedRiemannHypothesis.TensorRate",
   "Reflection.Mirror", "SpectralPrice", "Recovery", "Rooted", "AxisBarrier",
   "AxisMirror", "AxisRecurring", "AxisGrowth", "GreenGridMatrix", "matrix_obstruction",
   "DerivedComparisonERH", "field_rh", "RiemannHypothesis"]

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => toString (env.header.moduleNames[i.toNat]!)
  | none => "(this file)"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := #[``GreenGrid.clear, ``GreenGrid.Direct.rows_of_margin,
    ``GreenGrid.Direct.row_guard]
  let all := walk env roots
  let names := all.toList.map toString
  let oai := names.filter (·.startsWith "OAI.")
  let mathlibLike (s : String) := s.startsWith "Mathlib" || s.startsWith "Init" ||
    s.startsWith "Lean" || s.startsWith "Std" || s.startsWith "Batteries" ||
    s.startsWith "Aesop" || s.startsWith "Qq" || s.startsWith "Plausible"
  let mods := all.toList.map (moduleOf env)
  let project := (all.toList.zip mods).filter fun (_, m) => !mathlibLike m
  let hits := names.filter fun s => forbidden.any fun f => (s.splitOn f).length > 1
  let oaiMods := ((all.toList.zip mods).filter fun (_, m) => m.startsWith "OAI").map (·.2)
  let oaiModSet := oaiMods.foldl (fun (acc : List String) m =>
    if acc.contains m then acc else m :: acc) []
  let lines := project.map fun (n, m) => s!"{m} {n}"
  IO.FS.writeFile "LadderTrace-names.txt" (String.intercalate "\n" (lines.mergeSort (fun a b => decide (a ≤ b))))
  logInfo m!"constants reached: {all.size}\n\
    outside Lean/Mathlib/dependencies: {project.length}\n\
    OAI-namespace constants: {oai.length}\n\
    OAI modules owning reached constants: {oaiModSet.length}\n\
    forbidden-name hits: {hits.length} {hits.take 20}"
