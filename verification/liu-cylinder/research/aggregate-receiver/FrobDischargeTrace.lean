import Mathlib.NumberTheory.LSeries.RiemannZeta
import AggregateDischarge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke

/-!
# The aggregate receiver with `FrobAnalytic` discharged

Independent ERH work, 25 December 2026. OpenAI's `frobAnalytic` (upstream 0a7d702, built here for
Lean 4.37 with its class field theory closure) supplies `FrobAnalytic K` for Galois subfields of `ℂ`.
The only remaining hypothesis is `BaseRH K`, the Riemann hypothesis for the abelian base field.
-/

noncomputable section
namespace AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- **Aggregate receiver, one hypothesis.** For a Galois number field inside `ℂ`: RH for its
abelian base and no aggregate excess force `ζ_K` to have no zero with `1/2 < Re z < 1`. -/
theorem zero_free_of_aggregate_galois (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (hbase : BaseRH K) (h : AggregateNoExcess K) {f : ℂ → ℂ} (hf : IsContinuation K f)
    {z : ℂ} (hl : 1 / 2 < z.re) (hu : z.re < 1) : f z ≠ 0 :=
  zero_free_of_aggregate_base (frobAnalytic K) hbase h hf hl hu

#print axioms zero_free_of_aggregate_galois

end AggregateReceiver

/-! ## Declaration walk (appended for the dependency check only) -/

open Lean Elab Command in
def FrobTrace.walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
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

def FrobTrace.forbidden : List String :=
  ["Transcendence.Tensor", "ExtendedRiemannHypothesis.Activation",
   "ExtendedRiemannHypothesis.Price", "ExtendedRiemannHypothesis.TensorRate",
   "Reflection.Mirror", "SpectralPrice", "Recovery", "Rooted", "AxisBarrier",
   "AxisMirror", "AxisRecurring", "AxisGrowth", "GreenGridMatrix", "matrix_obstruction",
   "DerivedComparisonERH", "field_rh", "RiemannHypothesis"]

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let moduleOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => toString (env.header.moduleNames[i.toNat]!)
    | none => "(this file)"
  let mathlibLike (s : String) := s.startsWith "Mathlib" || s.startsWith "Init" ||
    s.startsWith "Lean" || s.startsWith "Std" || s.startsWith "Batteries" ||
    s.startsWith "Aesop" || s.startsWith "Qq" || s.startsWith "Plausible"
  let dedup (l : List String) : List String :=
    (l.foldl (fun (acc : List String) m => if acc.contains m then acc else m :: acc) []).mergeSort
      (fun a b => decide (a ≤ b))
  let mut report : Array String := #[]
  let mut allLines : Array String := #[]
  for root in #[``AggregateReceiver.zero_free_of_aggregate_galois] do
    let all := (FrobTrace.walk env #[root]).toList
    let mods := all.map moduleOf
    let pairs := all.zip mods
    let project := pairs.filter fun (_, m) => !mathlibLike m
    let strip (s : String) : String :=
      String.intercalate "ERH_NS" (s.splitOn "ExtendedRiemannHypothesis")
    let hits := (all.map toString).filter fun s =>
      FrobTrace.forbidden.any fun f => ((strip s).splitOn f).length > 1
    let rh := all.contains ``RiemannHypothesis
    let projMods := dedup (project.map (·.2))
    let oaiMods := projMods.filter (·.startsWith "OAI")
    let ownMods := projMods.filter fun m => !m.startsWith "OAI"
    report := report.push s!"{root}: constants {all.length}, outside Mathlib/core {project.length}, \
      modules outside Mathlib/core {projMods.length} (OAI {oaiMods.length}, other {ownMods.length}), \
      forbidden-name hits {hits.length} {hits.take 10}"
    report := report.push s!"  Mathlib RiemannHypothesis reached: {rh}"
    report := report.push s!"  OAI modules: {oaiMods}"
    report := report.push s!"  non-OAI modules: {ownMods}"
    allLines := allLines ++ (project.map fun (n, m) => s!"{root} {m} {n}").toArray
  IO.FS.writeFile "~/ERH-Link/independent-erh-master/lean/FrobDischarge-names.txt"
    (String.intercalate "\n" allLines.toList)
  logInfo (String.intercalate "\n" report.toList)
