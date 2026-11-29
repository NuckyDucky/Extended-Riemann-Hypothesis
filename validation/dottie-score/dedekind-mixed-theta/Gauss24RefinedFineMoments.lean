import Gauss24RefinedTable

namespace FieldTarget

set_option exponentiation.threshold 1024

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem gauss24Refined_fine_moments_checked : ∀ k : Fin 48,
    |rationalPanelIntegerMomentResidual gauss24RefinedDenominator gauss24RefinedPair k.val| *
      (4 * 10 ^ 79) ≤ ((k.val : ℤ) + 1) * gauss24RefinedDenominator ^ (k.val + 1) := by
  decide +kernel

theorem gauss24Refined_fine_moment_error {k : ℕ} (hk : k < 48) :
    |(panelMoment k : ℝ) - ∑ i : Fin 24, (gauss24RefinedWeight i : ℝ) *
      (gauss24RefinedNode i : ℝ) ^ k| ≤ 1 / (4 * 10 ^ 79) := by
  have hD : 0 < gauss24RefinedDenominator := by decide +kernel
  have hQ : 0 < (4 * 10 ^ 79 : ℤ) := by decide +kernel
  simpa only [gauss24RefinedWeight, gauss24RefinedNode, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat] using
    rationalPanel_integer_moment_error hD hQ (gauss24Refined_fine_moments_checked ⟨k, hk⟩)

#print axioms gauss24Refined_fine_moment_error

end FieldTarget
