import GaussianPolynomialDiskWitness
import DedekindMixedThetaCompletedRings
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! An affine predictor's effect on the actual field reading, and soundness of
independent model enclosures on a disk. -/

namespace FieldTarget.PaintedDisk

open Complex Metric NumberField Set

/-- Use a fixed value at the center and cancel the predicted logarithmic slope. -/
def affineWeight (a q c z : ℂ) : ℂ := a * (1 - q * (z - c))

/-- The derivative uses the actual derivative of the reading at the center. -/
theorem hasDerivAt_affineWeightedReading {F : ℂ → ℂ} {F' a q c : ℂ}
    (hF : HasDerivAt F F' c) :
    HasDerivAt (fun z => affineWeight a q c z * F z) (a * (F' - q * F c)) c := by
  have hW : HasDerivAt (affineWeight a q c) (-(a * q)) c := by
    simpa [affineWeight] using!
      ((((hasDerivAt_id c).sub_const c).const_mul q).const_sub (1 : ℂ)).const_mul a
  have hProduct := hW.mul hF
  change HasDerivAt (fun z => affineWeight a q c z * F z)
    (-(a * q) * F c + affineWeight a q c c * F') c at hProduct
  convert hProduct using 1
  simp [affineWeight]
  ring

/-- At a strip input the same formula applies to the mixed-theta completion. -/
theorem hasDerivAt_affineWeightedCompletedReading (K : Type*) [Field K] [NumberField K]
    {a q c : ℂ} (h0 : 0 < c.re) (h1 : c.re < 1) :
    HasDerivAt (fun z => affineWeight a q c z * mixedThetaCompletedReading K z)
      (a * (deriv (mixedThetaCompletedReading K) c - q * mixedThetaCompletedReading K c)) c := by
  have hOpen : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage continuous_re
  have hc : c ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  exact hasDerivAt_affineWeightedReading
    (((mixedThetaCompletedReading_differentiableOn K).differentiableAt
      (hOpen.mem_nhds hc)).hasDerivAt)

/-- A center residual, model variation and weight variation bound the weighted
model on the disk. The enclosure error is charged at the full weight norm. -/
theorem ne_zero_on_closedBall_of_centered_weighted_model
    {F P W : ℂ → ℂ} {c : ℂ} {r B H V A C E : ℝ}
    (hCenter : ‖W c * P c + I‖ ≤ H) (hB : ‖P c‖ ≤ B)
    (hV : ∀ z ∈ closedBall c r, ‖P z - P c‖ ≤ V)
    (hA : ∀ z ∈ closedBall c r, ‖W z - W c‖ ≤ A)
    (hC : ∀ z ∈ closedBall c r, ‖W z‖ ≤ C)
    (hE : ∀ z ∈ closedBall c r, ‖F z - P z‖ ≤ E)
    (hBudget : H + (C * V + A * B) + C * E < 1) :
    ∀ z ∈ closedBall c r, F z ≠ 0 := by
  intro z hz
  have hResidual : ‖W z * P z + I‖ ≤ H + (C * V + A * B) := by
    rw [show W z * P z + I =
      (W c * P c + I) + (W z * (P z - P c) + (W z - W c) * P c) by ring]
    refine (norm_add_le _ _).trans (add_le_add hCenter ((norm_add_le _ _).trans ?_))
    rw [norm_mul, norm_mul]
    exact add_le_add
      (mul_le_mul (hC z hz) (hV z hz) (norm_nonneg _) ((norm_nonneg _).trans (hC z hz)))
      (mul_le_mul (hA z hz) hB (norm_nonneg _) ((norm_nonneg _).trans (hA z hz)))
  exact ne_zero_of_weighted_reading_budget (hC z hz) hResidual (hE z hz) hBudget

/-- The affine weight has explicit norm and variation costs. The model and its
uniform error are separate inputs, so changing the predictor leaves them intact. -/
theorem ne_zero_on_closedBall_of_affine_model
    {F P : ℂ → ℂ} {a q c : ℂ} {r B H V E : ℝ}
    (hCenter : ‖a * P c + I‖ ≤ H) (hB : ‖P c‖ ≤ B)
    (hV : ∀ z ∈ closedBall c r, ‖P z - P c‖ ≤ V)
    (hE : ∀ z ∈ closedBall c r, ‖F z - P z‖ ≤ E)
    (hBudget : H + (‖a‖ * (1 + ‖q‖ * r) * V + ‖a‖ * ‖q‖ * r * B) +
      ‖a‖ * (1 + ‖q‖ * r) * E < 1) :
    ∀ z ∈ closedBall c r, F z ≠ 0 := by
  apply ne_zero_on_closedBall_of_centered_weighted_model
    (W := affineWeight a q c) (by simpa [affineWeight] using hCenter) hB hV _ _ hE hBudget
  · intro z hz
    have hzr : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    rw [show affineWeight a q c z - affineWeight a q c c = -(a * q * (z - c)) by
      simp [affineWeight]
      ring, norm_neg, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hzr (by positivity)
  · intro z hz
    have hzr : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    rw [affineWeight, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hzr (norm_nonneg q)) 1

/-- The same uniform affine-model certificate applies to a scaled completion
and yields nonvanishing of the actual continuation on a disk in the strip. -/
theorem mixedThetaContinuation_ne_zero_of_affine_model (K : Type*) [Field K] [NumberField K]
    {P : ℂ → ℂ} {a q c scale : ℂ} {r B H V E : ℝ}
    (hStrip : closedBall c r ⊆ Complex.re ⁻¹' Ioo (0 : ℝ) 1)
    (hCenter : ‖a * P c + I‖ ≤ H) (hB : ‖P c‖ ≤ B)
    (hV : ∀ z ∈ closedBall c r, ‖P z - P c‖ ≤ V)
    (hE : ∀ z ∈ closedBall c r, ‖scale * mixedThetaCompletedReading K z - P z‖ ≤ E)
    (hBudget : H + (‖a‖ * (1 + ‖q‖ * r) * V + ‖a‖ * ‖q‖ * r * B) +
      ‖a‖ * (1 + ‖q‖ * r) * E < 1) :
    ∀ z ∈ closedBall c r, mixedThetaContinuation K z ≠ 0 := by
  intro z hz hZero
  have hNonzero := ne_zero_on_closedBall_of_affine_model
    (F := fun w => scale * mixedThetaCompletedReading K w) hCenter hB hV hE hBudget z hz
  have hzStrip := hStrip hz
  rw [(mixedThetaCompletedReading_zero_iff K z hzStrip.1 hzStrip.2).mpr hZero, mul_zero] at hNonzero
  exact hNonzero rfl

#print axioms hasDerivAt_affineWeightedReading
#print axioms hasDerivAt_affineWeightedCompletedReading
#print axioms ne_zero_on_closedBall_of_centered_weighted_model
#print axioms ne_zero_on_closedBall_of_affine_model
#print axioms mixedThetaContinuation_ne_zero_of_affine_model

end FieldTarget.PaintedDisk
