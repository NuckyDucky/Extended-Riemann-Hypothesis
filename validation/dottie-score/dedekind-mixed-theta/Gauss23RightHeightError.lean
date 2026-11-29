import Gauss23RightBandCell

/-! A rational upper bound for the right-half rectangle error at a specified height ceiling. -/

namespace FieldTarget

open DottieOriented.NativeSpectrum.MellinFixed

noncomputable section

def gauss23RightErrorBudget (outer inner : ℕ) : ℝ :=
  1 / 10 ^ 23 +
    (20880 * (11 / 4) ^ outer * (1 / 6) ^ (48 : ℕ) + 6960 * (11 / 4) ^ inner / 10 ^ 30) +
    8352 * (2 * (5 / 2) ^ (36 : ℕ) / ((36 : ℕ).factorial : ℝ))

private theorem exp_le_rational_power_of_le (n : ℕ) {x : ℝ} (hx : x ≤ n) :
    Real.exp x ≤ (11 / 4 : ℝ) ^ n := by
  calc
    _ ≤ Real.exp ((n : ℝ) * 1) := Real.exp_le_exp.mpr (by simpa only [mul_one] using hx)
    _ = Real.exp 1 ^ n := Real.exp_nat_mul 1 n
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _

theorem gauss23_right_centeredTaylor_error_of_height_ceiling {T : ℝ} (outer inner : ℕ)
    (hOuter : (T + 1) * (3 / 4) ≤ outer) (hInner : (T + 1) / 4 ≤ inner)
    (slope : Bool) (t : ℝ) {w : ℂ} (hx₀ : 1 / 2 ≤ w.re) (hx₁ : w.re ≤ 7 / 8)
    (hy : |w.im| ≤ T) (hd : |w.im - t| ≤ 1 / 2) :
    ‖(if slope then deriv discriminant23CharacterFold w else discriminant23CharacterFold w) -
        gauss23CenteredTaylor slope t 36 w‖ < gauss23RightErrorBudget outer inner := by
  have hx : |w.re - 1 / 2| ≤ (3 / 8 : ℝ) := abs_le.mpr
    ⟨by linarith only [hx₀], by linarith only [hx₁]⟩
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hx2 hy2
  have hn : ‖w - gauss23CriticalPoint t‖ ≤ (5 / 8 : ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, gauss23CriticalPoint]
    norm_num at hx2 hy2
    nlinarith only [hx2, hy2]
  have hReading := discriminant23_gaussReading_error_of_height slope
    (by linarith only [hx₀]) (by linarith only [hx₁])
  have h := discriminant23_gaussCenteredTaylor_error_lt_of_reading slope t 36 hReading hn (by norm_num)
  have hLarge := exp_le_rational_power_of_le outer
    (show (|w.im| + 1) * (3 / 4) ≤ (outer : ℝ) by linarith only [hy, hOuter])
  have hSmall := exp_le_rational_power_of_le inner
    (show (|w.im| + 1) / 4 ≤ (inner : ℝ) by linarith only [hy, hInner])
  have hExpBound : discriminant23GaussErrorBudget |w.im| ≤ 1 / 10 ^ 23 +
      (20880 * (11 / 4 : ℝ) ^ outer * (1 / 6) ^ (48 : ℕ) +
        6960 * (11 / 4 : ℝ) ^ inner / 10 ^ 30) := by
    unfold discriminant23GaussErrorBudget
    gcongr
  refine h.trans_le ?_
  unfold gauss23RightErrorBudget
  rw [show (4 * (5 / 8 : ℝ)) = 5 / 2 by norm_num]
  have hTail : (0 : ℝ) ≤ 2 * (5 / 2) ^ (36 : ℕ) / ((36 : ℕ).factorial : ℝ) := by positivity
  have hMass : (if slope then (8352 : ℝ) else 2088) ≤ 8352 := by cases slope <;> norm_num
  exact add_le_add hExpBound (mul_le_mul_of_nonneg_right hMass hTail)

#print axioms gauss23_right_centeredTaylor_error_of_height_ceiling

end

end FieldTarget
