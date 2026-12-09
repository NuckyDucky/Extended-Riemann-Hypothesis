import Mathlib

namespace ERH.ExternalResearch.Holtz

/-- Exact auxiliary-cutoff error accounting from the algebra in Lemma 4.1. -/
theorem two_cutoff_error_bound (Rx RQX R1X c EQ E1 : ℝ)
    (hc : 0 ≤ c) (hQ : |RQX| ≤ EQ) (h1 : |R1X| ≤ E1) :
    |(Rx - RQX + c * R1X) - Rx| ≤ EQ + c * E1 := by
  rw [show (Rx - RQX + c * R1X) - Rx = -RQX + c * R1X by ring]
  calc
    | -RQX + c * R1X| ≤ |-RQX| + |c * R1X| := abs_add_le _ _
    _ = |RQX| + c * |R1X| := by rw [abs_neg, abs_mul, abs_of_nonneg hc]
    _ ≤ EQ + c * E1 := add_le_add hQ (mul_le_mul_of_nonneg_left h1 hc)

/-- An x^(-2) auxiliary error at x = j^4 has weight 4*C/j^5. -/
theorem fourth_power_weighted_error (j C u R : ℝ) (hj : 0 < j)
    (h : |u - R| ≤ C / (j ^ 4) ^ 2) :
    4 * j ^ 3 * |u - R| ≤ 4 * C / j ^ 5 := by
  calc
    4 * j ^ 3 * |u - R| ≤ 4 * j ^ 3 * (C / (j ^ 4) ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4 * C / j ^ 5 := by
      field_simp [ne_of_gt hj]
      <;> ring

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.two_cutoff_error_bound
#print axioms ERH.ExternalResearch.Holtz.fourth_power_weighted_error
