import LiuAverageParityGrid
import LiuAverageHalfPlane
import OddTwoGrids

/-! The two grids are the alternating jumps of the same parity
kernel that gives the logarithm of the factorial quotient. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Finset SuperZeta SuperZeta.RelativeSeries

theorem parity_base (n : ℕ) : parityPoint (2*n) = base n := by
  rw [parityPoint,base,Reference.eigenvalue]
  push_cast
  ring

theorem parity_grid (n : ℕ) : parityPoint (2*n+1) = grid n := by
  rw [parityPoint,grid,endpoint]
  push_cast
  ring

theorem two_grid_integral_prefix {w : ℂ} (h : 0 < w.re) (N : ℕ) :
    (realTerm (w/2) + ∑ n ∈ range N, integerResidual n (w/2)) -
      (realTerm (w/2) + ∑ n ∈ range N, residual n (w/2)) =
      2 * parityScale w * (w * ∫ x in 0..parityCut (2*N), parityIntegrand w x) := by
  rw [two_grid_prefix, ← parityPoint_sum h]
  simp_rw [parity_base,parity_grid]

theorem two_grid_integral {w : ℂ} (h : 0 < w.re) :
    integerSeries (w/2) - relative (w/2) =
      2 * parityScale w * (w * parityIntegral w) := by
  have hs : 0 < (w/2).re := by rw [Complex.div_ofNat_re]; positivity
  have hc := parityPoint_limit h
  simp_rw [parity_base,parity_grid] at hc
  exact tendsto_nhds_unique (two_grid_sum hs).tendsto_sum_nat hc

theorem two_grid_liu {w : ℂ} (h : 0 < w.re) :
    integerSeries (w/2) - relative (w/2) =
      2 * parityScale w * (w * ((Real.log 2:ℂ) * liuTransform (w-1))) := by
  rw [liuTransform_mul,two_grid_integral h]

theorem liu_zero_iff_grids {w : ℂ} (h : 0 < w.re) :
    liuTransform (w-1) = 0 ↔ integerSeries (w/2) = relative (w/2) := by
  have hw : w ≠ 0 := by intro he; simp [he] at h
  conv_rhs => rw [← sub_eq_zero, two_grid_liu h]
  simp only [mul_eq_zero,parityScale_ne,hw,log_two_ne,OfNat.ofNat_ne_zero,false_or]

theorem liu_zero_iff_zeta {w : ℂ} (h : 0 < w.re) (hu : w.re < 1) :
    liuTransform (w-1) = 0 ↔ riemannZeta w = 0 := by
  have hs : 0 < (w/2).re := by rw [Complex.div_ofNat_re]; positivity
  have ht : (w/2).re < 1/2 := by rw [Complex.div_ofNat_re]; linarith
  rw [liu_zero_iff_grids h,two_grid_iff hs ht,show 2*(w/2) = w by ring]

theorem rational_iff_liu :
    rectangles ℚ ↔ ∀ w : ℂ, 1/2 < w.re → w.re < 1 → liuTransform (w-1) ≠ 0 := by
  rw [rational_field_rectangles_iff,← pole_half_iff]
  constructor
  · intro hn w hw hu he
    have h := (liu_zero_iff_zeta (by linarith : 0 < w.re) hu).mp he
    have hne : w ≠ 1 := by intro h1; simp [h1] at hu
    exact hn w hw (by rw [poleRemoved,Function.update_of_ne hne,h,mul_zero])
  · intro hn w hw
    by_cases h1 : w = 1
    · simp [h1,poleRemoved]
    rw [poleRemoved,Function.update_of_ne h1]
    refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
    rcases lt_or_ge w.re 1 with hu | hu
    · exact mt (liu_zero_iff_zeta (by linarith : 0 < w.re) hu).mpr (hn w hw hu)
    · exact riemannZeta_ne_zero_of_one_le_re hu

theorem rational_iff_two_grids :
    rectangles ℚ ↔ ∀ s : ℂ, 1/4 < s.re → s.re < 1/2 → integerSeries s ≠ relative s := by
  rw [rational_iff_liu]
  constructor
  · intro hn s hs hu he
    have ht : (2*s).re = 2*s.re := by simp [two_mul]
    apply hn (2*s) (by linarith) (by linarith)
    rw [liu_zero_iff_grids (by linarith : 0 < (2*s).re),show 2*s/2 = s by ring]
    exact he
  · intro hn w hw hu he
    have ht : (w/2).re = w.re/2 := by rw [Complex.div_ofNat_re]
    exact hn (w/2) (by linarith) (by linarith)
      ((liu_zero_iff_grids (by linarith : 0 < w.re)).mp he)

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.two_grid_integral_prefix
#print axioms FieldTarget.LiuAverage.two_grid_liu
#print axioms FieldTarget.LiuAverage.liu_zero_iff_zeta
#print axioms FieldTarget.LiuAverage.rational_iff_liu
#print axioms FieldTarget.LiuAverage.rational_iff_two_grids
