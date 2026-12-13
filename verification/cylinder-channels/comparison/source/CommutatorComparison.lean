/-
The gain comparison is adapted from OpenAI's Comparison/CriticalLine.lean
at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The crossing here takes place in a prescribed field and subgroup.
-/
import CommutatorField
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists

namespace FieldTarget.PrimePairs.CommutatorComparison

open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]

/-- One auxiliary prime suffices, and the test is restricted to the
nonidentity part of the derived subgroup. Its threshold may depend on g and P. -/
def NoDerivedExcess : Prop :=
  ∃ q : ℕ, q.Prime ∧ ∀ g ∈ commutator Gal(K/ℚ), g ≠ 1 → ∀ P : ScaleParams,
    ∀ᶠ s in Scale.large q P, ¬ s.Excess g

/-- The two intermediate bounds apply to one fixed field, including a
specified arithmetic Frobenius and growth parameters. -/
theorem eventually_no_excess (upper : ArithmeticBound) (lower : GainLowerBound)
    (Q : DigitPrime K) (large : 1000000 ≤ Q.q) (g : Gal(K/ℚ)) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P, ¬ s.Excess g := by
  obtain ⟨H, J, bound⟩ := upper K (CommutatorField.field_chebotarev K) Q
  obtain ⟨C, build⟩ := lower K Q large P H J
  obtain ⟨B, cap⟩ := bound P g C
  obtain ⟨R, hR⟩ := exists_gt B
  filter_upwards [build R, cap] with s data bounded hExcess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, le_gain⟩ := data
  exact hR.not_ge (le_gain.trans (bounded hExcess adm))

theorem test_of_bounds (upper : ArithmeticBound) (lower : GainLowerBound) :
    NoDerivedExcess K := by
  obtain ⟨Q, large⟩ := hasDigitPrimes K 1000000
  exact ⟨Q.q, Q.prime_q, fun g _ _ P => eventually_no_excess K upper lower Q large.le g P⟩

end FieldTarget.PrimePairs.CommutatorComparison

#print axioms FieldTarget.PrimePairs.CommutatorComparison.eventually_no_excess
#print axioms FieldTarget.PrimePairs.CommutatorComparison.test_of_bounds
