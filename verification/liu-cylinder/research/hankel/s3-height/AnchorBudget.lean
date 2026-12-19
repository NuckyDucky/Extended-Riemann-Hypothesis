import QuarticProbe

/-!
Algebra for the low samples and the unknown part of the zero sum.
Each bound on that sum is an explicit input to the budget comparisons.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Quartic

/-- Complete the square in the real part of the polynomial. -/
theorem imaginary_loss (w p : ℂ) (ha : 0 < w.re) :
    -(w.re^2+w.im^2)/w.re * p.im^2 ≤ (w*p^2).re := by
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  simp only [pow_two, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg (w.re*p.re-w.im*p.im)]

/-- The product estimate used on the vertical pair.
Here v = |λ|/x and c is the cosine of the argument of λ. -/
theorem radial_shrink {v c : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 92/100) (hc : 99999/100000 ≤ c) :
    1 - 2*c*v + v^2 ≤ (1-99/100*v)^2 := by
  nlinarith [mul_nonneg hv (sub_nonneg.mpr hv'),
    mul_nonneg hv (sub_nonneg.mpr hc)]

/-- It is enough to check normalized monomial degrees 0 through 12. -/
theorem beyond_twelve {z A : ℝ} (hz : 0 ≤ z) (h : z ≤ 92/100) (ha : 0 ≤ A)
    {k : ℕ} (hk : 12 ≤ k) : (A+(k+1:ℕ))*z^(k+1) ≤ (A+k)*z^k := by
  rw [pow_succ, mul_comm (z^k), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz _)
  have hk' : (12:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ A+k+1 by linarith) (sub_nonneg.mpr h)]

/-- The term in the numerator is bounded in absolute value by
1/(1-r) when the height is no larger than the interpolation product. -/
theorem remainder_cost {r mass e : ℝ} (hr : r ≤ 1/2)
    (hm : mass ≤ 1/400) (he : e^2 ≤ mass/(1-r)^2) : e^2 ≤ 1/100 := by
  have hd : 0 < 1-r := by linarith
  apply he.trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1/2-r)]

/-- Strict positivity for the variation class with no interpolation error. -/
theorem strict_reading {F E s : ℝ} (hE : 0 < E) (hs : s^2 ≤ 4/5*E)
    (hf : E-s^2 ≤ F) : 0 < F := by linarith

/-- The same bound with a remainder implies the finite prime inequality. -/
theorem interpolated_height {F E H s e : ℝ} (hs : s^2 ≤ 4/5*E)
    (he : e^2 ≤ 1/100) (hf : E-(s+e)^2 ≤ F)
    (ht : F-65/72 ≤ H) : -1/20 ≤ F ∧ -1 < H := by
  have h : -1/20 ≤ F := by nlinarith [sq_nonneg (s-4*e)]
  exact ⟨h, by linarith⟩

/-- Real factors consume one slot and conjugate pairs consume two.
First fill with pairs. When the requested number of slots is odd,
one additional real factor suffices if available. -/
theorem root_allocation (inner singles pairs : ℕ) (hi : inner ≤ 312)
    (h : inner + singles + 2*pairs ≤ 4408) :
    ∃ u ≤ singles, ∃ v ≤ pairs, inner + u + 2*v ≤ 312 ∧
      singles - u + 2*(pairs-v) ≤ 4096 := by
  let v := min pairs ((312-inner)/2)
  let u := min singles (312-inner-2*v)
  refine ⟨u, min_le_left _ _, v, min_le_left _ _, ?_, ?_⟩ <;>
    dsimp [u, v] <;> omega

end FieldTarget.CylinderThesis.Quartic
