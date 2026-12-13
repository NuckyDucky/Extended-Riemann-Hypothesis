import Mathlib

namespace ERH.ExternalResearch

/-- The second derivative in the transfer from a relative Riesz primitive.
For a Gaussian of width `x`, take `a = Real.pi / x ^ 2`. -/
theorem gaussian_riesz_second_deriv (a t : ℝ) :
    deriv (deriv (fun u : ℝ => u * Real.exp (-a * u ^ 2))) t =
      2 * a * t * (2 * a * t ^ 2 - 3) * Real.exp (-a * t ^ 2) := by
  have exponent (u : ℝ) :
      HasDerivAt (fun v : ℝ => -a * v ^ 2) (-a * (2 * u)) u := by
    convert ((hasDerivAt_id u).pow 2).const_mul (-a) using 1 <;> simp
  have first : deriv (fun u : ℝ => u * Real.exp (-a * u ^ 2)) =
      fun u => (1 - 2 * a * u ^ 2) * Real.exp (-a * u ^ 2) := by
    funext u
    refine ((hasDerivAt_id u).mul (exponent u).exp).deriv.trans ?_
    simp only [id_eq]
    ring
  have poly : HasDerivAt (fun u : ℝ => 1 - 2 * a * u ^ 2) (-(4 * a * t)) t := by
    apply ((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id t).pow 2).const_mul (2 * a))).congr_deriv
    simp
    ring
  rw [first]
  refine (poly.mul (exponent t).exp).deriv.trans ?_
  ring

/-- At positive width and positive coordinate the kernel has the sign of
`2 * π * t² - 3 * x²`. -/
theorem gaussian_riesz_kernel_nonneg_iff {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 ≤ deriv (deriv (fun u : ℝ => u * Real.exp (-(Real.pi / x ^ 2) * u ^ 2))) t ↔
      3 * x ^ 2 ≤ 2 * Real.pi * t ^ 2 := by
  rw [gaussian_riesz_second_deriv, mul_nonneg_iff_of_pos_right (Real.exp_pos _),
    mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * (Real.pi / x ^ 2) * t),
    sub_nonneg]
  rw [show 2 * (Real.pi / x ^ 2) * t ^ 2 = (2 * Real.pi * t ^ 2) / x ^ 2 by ring]
  exact le_div_iff₀ (sq_pos_of_pos hx)

end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.gaussian_riesz_second_deriv
#print axioms ERH.ExternalResearch.gaussian_riesz_kernel_nonneg_iff
