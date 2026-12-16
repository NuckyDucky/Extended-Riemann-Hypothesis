import LiuAverageGaussian
import Mathlib.Analysis.Real.Pi.Bounds

/-! Distinguish the error of the unconditional estimate from the actual error. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Real Filter

/-- For any fixed admissible δ, the explicit factorial upper error
eventually exceeds every constant multiple of Liu's allowance. This is a
statement about that upper bound, with no lower bound on the prime sum. -/
theorem factorial_error_larger {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, C * tolerance δ T < fluctuation δ T := by
  filter_upwards [eventually_gt_atTop ((4 * max C 0)^2)] with T hT
  have ht : 0 < T := lt_of_le_of_lt (sq_nonneg _) hT
  have he : tolerance δ T ≤ 1 / (T/4+1) := by
    unfold tolerance
    calc
      _ ≤ exp (-(T/4)) := by apply exp_monotone; nlinarith
      _ = 1 / exp (T/4) := by rw [exp_neg, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (add_one_le_exp _)
  have hs := (lt_sqrt (by positivity)).mpr hT
  have hb : 2*π*(δ^2/10^12*T) ≤ T := by
    have hd' : δ^2 ≤ 1 := by nlinarith
    have h : 2*π*δ^2 ≤ 10^12 := by
      linarith [mul_le_mul_of_nonneg_left hd' pi_pos.le,pi_lt_four]
    linarith [mul_le_mul_of_nonneg_right h ht.le]
  calc
    _ ≤ max C 0 * tolerance δ T :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
    _ ≤ max C 0 * (1/(T/4+1)) := mul_le_mul_of_nonneg_left he (le_max_right _ _)
    _ < 1 / √T := by
      rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_lt_mul_of_pos_right hs (sqrt_pos.mpr ht)
      rw [mul_self_sqrt ht.le] at hh
      linarith
    _ ≤ fluctuation δ T := by
      unfold fluctuation
      have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
      exact div_le_div₀ (by linarith) (by linarith) (by positivity) (sqrt_le_sqrt hb)

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.factorial_error_larger
