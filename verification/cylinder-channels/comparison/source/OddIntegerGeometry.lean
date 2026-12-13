import OddIntegerAngle

/-!
# First-order displacement of a conjugate pair

The integer grid removes the constant horizontal offset. I bound
the sum of the two displacements before taking norms.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real
open scoped ComplexConjugate
noncomputable section

def grid (n : ℕ) : ℂ := ((endpoint n)^2 : ℝ)
def endpointGap (n : ℕ) : ℝ := (endpoint n)^2 - (node n).re

theorem grid_real (n : ℕ) : ((n:ℝ)+1)^2 / 2 ≤ (grid n).re := by
  have h : (n:ℝ)+1 ≤ endpoint n := by
    unfold endpoint
    nlinarith [pi_gt_three,Nat.cast_nonneg (α:=ℝ) n]
  rw [grid,Complex.ofReal_re]
  linarith [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (endpoint n)]

theorem gap_real (n : ℕ) :
    0 ≤ endpointGap n ∧ endpointGap n ≤ 7*(levelHeight n)^2 := by
  let t := levelHeight n
  have hx : 0 < x t :=
    (show 0 < position n by unfold position; positivity).trans_le (level_coordinates n).2.1
  obtain ⟨hl,hu⟩ := angle_product n
  have hs : endpoint n - x t ≤ 2 := by
    have h := (level_coordinates n).2.1
    unfold endpoint
    unfold position at h
    unfold t
    linarith [pi_lt_four]
  have he : endpointGap n =
      2*((endpoint n-x t)*x t) + (endpoint n-x t)^2 + t^2 := by
    simp only [endpointGap,node,pow_two,Complex.mul_re,u,t]
    ring
  have hd : (endpoint n-x t)^2 ≤ 4 := by
    exact (pow_le_pow_left₀ hl hs 2).trans (by norm_num)
  rw [he]
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hl hx.le))
        (sq_nonneg _)) (sq_nonneg _)
  · have ht : 1 < t := lt_trans (by norm_num) (height_lower n)
    change (endpoint n-x t)*x t < t^2 at hu
    change _ ≤ 7*t^2
    nlinarith

theorem gap_sum (n : ℕ) :
    ‖(node n-grid n) + (conj (node n)-grid n)‖ ≤ 14*(levelHeight n)^2 := by
  have he : (node n-grid n) + (conj (node n)-grid n) =
      -((2*endpointGap n : ℝ):ℂ) := by
    rw [show ∀ a b c : ℂ, a-c+(b-c) = a+b-2*c by intros; ring, Complex.add_conj]
    unfold grid endpointGap
    push_cast
    ring
  rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (by norm_num) (gap_real n).1)]
  linarith [(gap_real n).2]

theorem gap_size (n : ℕ) :
    ‖node n-grid n‖ ≤ 40*((n:ℝ)+1)*levelHeight n := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hx := (show 0 < position n by unfold position; positivity).trans_le
    (level_coordinates n).2.1
  have ht := (levelHeight_spec n).1
  have him : (node n-grid n).im = 2*x (levelHeight n)*levelHeight n := by
    simp only [node,grid,Complex.sub_im,Complex.ofReal_im,pow_two,Complex.mul_im,u]
    ring
  have hre : (node n-grid n).re = -endpointGap n := by
    simp only [Complex.sub_re,grid,Complex.ofReal_re,endpointGap,neg_sub]
  rw [him,hre,abs_neg,abs_of_nonneg (gap_real n).1,abs_of_pos (by positivity)]
  nlinarith [(gap_real n).2, mul_le_mul_of_nonneg_right (level_growth n).1 ht.le,
    mul_le_mul_of_nonneg_right (level_coordinates n).2.2.2 ht.le]

theorem gap_conj (n : ℕ) : ‖conj (node n)-grid n‖ = ‖node n-grid n‖ := by
  simpa only [map_sub,grid,Complex.conj_ofReal] using Complex.norm_conj (node n-grid n)

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.grid_real
#print axioms SuperZeta.RelativeSeries.gap_real
#print axioms SuperZeta.RelativeSeries.gap_sum
#print axioms SuperZeta.RelativeSeries.gap_size
#print axioms SuperZeta.RelativeSeries.gap_conj
