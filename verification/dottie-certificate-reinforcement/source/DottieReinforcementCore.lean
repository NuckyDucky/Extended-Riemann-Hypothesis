import DedekindWeightedDottieCompleteness

/-!
Reusable rational weighted certificates in the existing finite-sample interface.
The coefficients are selected from a proved existence theorem. They are not an
explicitly computed coefficient table.
-/

namespace FieldTarget

open Complex Metric Set
open SuperZeta.StirlingCorrection

/-- Finite rational polynomial data together with the existing sample,
derivative, and Mellin-tail certificate. -/
structure DottieRationalWeightedCertificate (K : Type) [Field K] [NumberField K]
    (T : ℝ) (n : ℕ) where
  coefficientCount : ℕ
  coefficients : Fin coefficientCount → ℚ × ℚ
  valid : IsDottieCompletedWeightedSampleCertificate K T n
    (dottieRationalWeight (dottieScaledRightCenter T n) coefficients)

/-- Select actual finite rational data from a proved existence statement. -/
noncomputable def DottieRationalWeightedCertificate.ofExists
    {K : Type} [Field K] [NumberField K] {T : ℝ} {n : ℕ}
    (h : ∃ (N : ℕ) (a : Fin N → ℚ × ℚ),
      IsDottieCompletedWeightedSampleCertificate K T n
        (dottieRationalWeight (dottieScaledRightCenter T n) a)) :
    DottieRationalWeightedCertificate K T n where
  coefficientCount := Classical.choose h
  coefficients := Classical.choose (Classical.choose_spec h)
  valid := Classical.choose_spec (Classical.choose_spec h)

theorem DottieRationalWeightedCertificate.hasSamples
    {K : Type} [Field K] [NumberField K] {T : ℝ} {n : ℕ}
    (c : DottieRationalWeightedCertificate K T n) :
    HasDottieCompletedWeightedSamples K T n :=
  ⟨dottieRationalWeight (dottieScaledRightCenter T n) c.coefficients, c.valid⟩

theorem DottieRationalWeightedCertificate.nonzero
    {K : Type} [Field K] [NumberField K] {T : ℝ} {n : ℕ}
    (c : DottieRationalWeightedCertificate K T n) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation K w ≠ 0 :=
  mixedTheta_ne_zero_of_dottie_weighted_samples K c.hasSamples hw

theorem reinforcement_dottie_radius_nonneg (n : ℕ) :
    0 ≤ dottieScaledRadius n := by
  unfold dottieScaledRadius
  exact mul_nonneg (by norm_num) (dottieRingScale_pos n).le

theorem reinforcement_dottie_radius_le (n : ℕ) :
    dottieScaledRadius n ≤ 31 / 128 := by
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [dottieScaledRadius, dottieRingScale]
  nlinarith only [hp]

theorem reinforcement_dottie_height_error {T : ℝ} {n : ℕ} {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    |w.im - (T - 1 / 512)| ≤ dottieScaledRadius n := by
  have hn : ‖w - dottieScaledRightCenter T n‖ ≤ dottieScaledRadius n := by
    simpa only [dist_eq_norm] using mem_closedBall.mp hw
  have hi := (Complex.abs_im_le_norm (w - dottieScaledRightCenter T n)).trans hn
  simpa only [Complex.sub_im, dottieScaledRightCenter] using hi

theorem reinforcement_dottie_abs_height_le {T : ℝ} {n : ℕ} {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    |w.im| ≤ |T - 1 / 512| + dottieScaledRadius n := by
  have he := reinforcement_dottie_height_error hw
  calc
    |w.im| = |(w.im - (T - 1 / 512)) + (T - 1 / 512)| := by congr 1; ring
    _ ≤ |w.im - (T - 1 / 512)| + |T - 1 / 512| := abs_add_le _ _
    _ ≤ |T - 1 / 512| + dottieScaledRadius n := by linarith only [he]

/-- Geometric containment in the supplied positive height-100 strip band. -/
theorem reinforcement_dottie_height100_band {T : ℝ} {n : ℕ}
    (hFit : (|T - 1 / 512 - 100| + dottieScaledRadius n) ^ 2 ≤ 5 / 64)
    {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    (|w.im| - 100) ^ 2 ≤ 5 / 64 := by
  have he := reinforcement_dottie_height_error hw
  have hb : |w.im - 100| ≤ |T - 1 / 512 - 100| + dottieScaledRadius n := by
    calc
      |w.im - 100| =
          |(w.im - (T - 1 / 512)) + (T - 1 / 512 - 100)| := by congr 1; ring
      _ ≤ |w.im - (T - 1 / 512)| + |T - 1 / 512 - 100| := abs_add_le _ _
      _ ≤ |T - 1 / 512 - 100| + dottieScaledRadius n := by linarith only [he]
  have hsq : (w.im - 100) ^ 2 ≤ 5 / 64 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (w.im - 100)) hb 2
    rw [sq_abs] at hpow
    exact hpow.trans hFit
  have hpos : 0 ≤ w.im := by nlinarith [sq_nonneg w.im]
  simpa only [abs_of_nonneg hpos] using hsq

theorem reinforcement_dottie_height100_fit (n : ℕ) :
    (|(100 + 1 / 512 : ℝ) - 1 / 512 - 100| + dottieScaledRadius n) ^ 2 ≤ 5 / 64 := by
  have hsq := pow_le_pow_left₀ (reinforcement_dottie_radius_nonneg n)
    (reinforcement_dottie_radius_le n) 2
  have hc : |(100 + 1 / 512 : ℝ) - 1 / 512 - 100| = 0 := by norm_num
  rw [hc, zero_add]
  nlinarith only [hsq]

#check @DottieRationalWeightedCertificate.ofExists
#check @DottieRationalWeightedCertificate.hasSamples
#check @DottieRationalWeightedCertificate.nonzero
#print axioms DottieRationalWeightedCertificate.ofExists
#print axioms DottieRationalWeightedCertificate.nonzero
#print axioms reinforcement_dottie_height100_band
#print axioms reinforcement_dottie_height100_fit

end FieldTarget

