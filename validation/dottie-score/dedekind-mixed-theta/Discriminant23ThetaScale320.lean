import Discriminant23ThetaScaleFine

namespace FieldTarget

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

def discriminant23ThetaScale320Numerator : ℕ :=
  2798430740359686703697039255509768625305123403801183145379743403195006246174750929896948591460717

def discriminant23ThetaScale320Denominator : ℕ := 2 ^ 320

noncomputable def discriminant23ThetaScale320Approx : ℝ :=
  (discriminant23ThetaScale320Numerator : ℝ) / (discriminant23ThetaScale320Denominator : ℝ)

private def sqrt23Lower : ℚ := 479583152331271954159743806416269391999670704190412934648530911444825723590746408249219144643691886061747 / 10 ^ 104

private def sqrt23Upper : ℚ := 479583152331271954159743806416269391999670704190412934648530911444825723590746408249219144643691886061748 / 10 ^ 104

private def piError : ℚ := 1 / 10 ^ 108

private def scaleApprox : ℚ :=
  (discriminant23ThetaScale320Numerator : ℚ) / (discriminant23ThetaScale320Denominator : ℚ)

theorem discriminant23_thetaScale_dyadic_320 :
    discriminant23ThetaScale320Approx ≤ discriminant23ThetaScale ∧
      discriminant23ThetaScale ≤ discriminant23ThetaScale320Approx +
        1 / (discriminant23ThetaScale320Denominator : ℝ) := by
  have hPi : |Real.pi - (machinPiPrefix 80 24 : ℝ)| ≤ (piError : ℝ) :=
    (abs_pi_sub_machinPiPrefix_le 80 24).trans (by norm_num [piError])
  have hPiLow : (machinPiPrefix 80 24 : ℝ) - (piError : ℝ) ≤ Real.pi := by
    linarith only [(abs_le.mp hPi).1]
  have hPiHigh : Real.pi ≤ (machinPiPrefix 80 24 : ℝ) + (piError : ℝ) := by
    linarith only [(abs_le.mp hPi).2]
  have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)
  have hNN := Real.sqrt_nonneg 23
  have hPos : 0 < Real.sqrt (23 : ℝ) := by positivity
  have hLo : (sqrt23Lower : ℝ) ≤ Real.sqrt 23 := by
    norm_num [sqrt23Lower]
    nlinarith only [hSq, hNN]
  have hHi : Real.sqrt 23 ≤ (sqrt23Upper : ℝ) := by
    norm_num [sqrt23Upper]
    nlinarith only [hSq, hNN]
  have hA : (scaleApprox : ℝ) = discriminant23ThetaScale320Approx := by
    simp only [scaleApprox, discriminant23ThetaScale320Approx, Rat.cast_div, Rat.cast_natCast]
  have hBelow : scaleApprox * sqrt23Upper ≤ 2 * (machinPiPrefix 80 24 - piError) := by
    decide +kernel
  have hAbove : 2 * (machinPiPrefix 80 24 + piError) ≤
      (scaleApprox + 1 / (discriminant23ThetaScale320Denominator : ℚ)) * sqrt23Lower := by
    decide +kernel
  unfold discriminant23ThetaScale
  constructor
  · apply (le_div_iff₀ hPos).2
    calc
      _ ≤ discriminant23ThetaScale320Approx * (sqrt23Upper : ℝ) :=
        mul_le_mul_of_nonneg_left hHi (by unfold discriminant23ThetaScale320Approx; positivity)
      _ ≤ 2 * ((machinPiPrefix 80 24 : ℝ) - (piError : ℝ)) := by
        rw [← hA]
        exact_mod_cast hBelow
      _ ≤ _ := mul_le_mul_of_nonneg_left hPiLow (by norm_num)
  · apply (div_le_iff₀ hPos).2
    calc
      _ ≤ 2 * ((machinPiPrefix 80 24 : ℝ) + (piError : ℝ)) :=
        mul_le_mul_of_nonneg_left hPiHigh (by norm_num)
      _ ≤ (discriminant23ThetaScale320Approx + 1 / (discriminant23ThetaScale320Denominator : ℝ)) *
          (sqrt23Lower : ℝ) := by
        rw [← hA]
        have h : ((2 * (machinPiPrefix 80 24 + piError) : ℚ) : ℝ) ≤
            (((scaleApprox + 1 / (discriminant23ThetaScale320Denominator : ℚ)) * sqrt23Lower : ℚ) : ℝ) :=
          Rat.cast_mono hAbove
        push_cast at h
        exact h
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo
        (by unfold discriminant23ThetaScale320Approx; positivity)

theorem discriminant23_thetaScale320_error :
    |discriminant23ThetaScale - discriminant23ThetaScale320Approx| ≤
      1 / (discriminant23ThetaScale320Denominator : ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr discriminant23_thetaScale_dyadic_320.1)]
  linarith only [discriminant23_thetaScale_dyadic_320.2]

#print axioms discriminant23_thetaScale_dyadic_320
#print axioms discriminant23_thetaScale320_error

end FieldTarget
