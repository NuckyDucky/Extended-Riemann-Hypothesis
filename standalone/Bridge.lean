/- Exercise the actual upstream LeanLink importer and dependency walk without
   activating Wolfram. The compiled TypeTheory check is a separate step. -/
import LeanLink.EnvStore
open Lean

def main (args : List String) : IO Unit := do
  let [lib] := args | throw <| IO.userError "expected library"
  let env ← LeanLink.loadEnv #["FiniteGridERH"] lib
  let root := `FieldTarget.FiniteGrid.supplied_erh
  let label := `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.label_slack
  let .ok (names, _) := LeanLink.bridgeCone env #[root]
    | throw <| IO.userError "LeanLink could not construct the dependency order"
  IO.println s!"LeanLink primary names: {names.size}"
  unless names.size == 161882 && names.back? == some root && names.contains label &&
      names[158400]? == some `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.integral_residue_kernel do
    throw <| IO.userError "unexpected LeanLink coverage or batch 34 boundary"
  IO.println "LEANLINK_CONE_PASS"
