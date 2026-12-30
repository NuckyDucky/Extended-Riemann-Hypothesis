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
