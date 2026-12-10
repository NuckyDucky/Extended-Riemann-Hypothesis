import Mathlib

namespace ERH.ExternalResearch.Holtz

open scoped BigOperators

/-- Scalar form of the signed finite-place comparison (Holtz, equation 8).
The two relative column norms must use the same selected local twist. -/
noncomputable def finitePlaceScore {ι : Type*} (S : Finset ι) (n : ℝ)
    (weight gain cost t₁ t₀ u₁ u₀ : ι → ℝ) : ℝ :=
  ∑ i ∈ S, weight i * (gain i -
    (cost i + (t₁ i - t₀ i) + (u₁ i - u₀ i)) / n)

/-- At each place a common basis change adds the same logarithmic
determinant to the twisted and untwisted column norm in each slot. -/
theorem finitePlaceScore_common_shift {ι : Type*} (S : Finset ι) (n : ℝ)
    (weight gain cost t₁ t₀ u₁ u₀ a b : ι → ℝ) :
    finitePlaceScore S n weight gain cost
      (fun i => t₁ i + a i) (fun i => t₀ i + a i)
      (fun i => u₁ i + b i) (fun i => u₀ i + b i) =
    finitePlaceScore S n weight gain cost t₁ t₀ u₁ u₀ := by
  unfold finitePlaceScore
  apply Finset.sum_congr rfl
  intro i _
  dsimp
  ring

/-- Aggregate signed local estimates without replacing them by absolute values. -/
theorem signed_finite_sum_le {ι : Type*} (S : Finset ι)
    (gain cost budget : ι → ℝ)
    (h : ∀ i ∈ S, gain i - cost i ≤ budget i) :
    (∑ i ∈ S, (gain i - cost i)) ≤ ∑ i ∈ S, budget i :=
  Finset.sum_le_sum h

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.finitePlaceScore_common_shift
#print axioms ERH.ExternalResearch.Holtz.signed_finite_sum_le
