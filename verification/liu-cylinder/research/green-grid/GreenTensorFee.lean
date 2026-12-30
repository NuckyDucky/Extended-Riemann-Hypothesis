import GreenInkTensor
import GreenJoin

/-! The sign of the joining fee is visible in the outer tensor.
Recovering its size from the product identity also uses the total net. -/
namespace GreenTensorFee
open GreenJoin GreenInkTensor
open FieldTarget.Spire.Block (ink)

theorem fee_product (a b : ℝ) :
    fee a b * (fee a b + |a+b|) = max (-(a*b)) 0 := by
  calc
    _ = (|a*b| - a*b)/2 := by
      rw [fee, abs_mul]
      linear_combination (sq_abs a + sq_abs b - sq_abs (a+b))/4
    _ = _ := by
      rcases le_total 0 (a*b) with h|h
      · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
        ring
      · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
        ring

theorem fee_ink (E V a F W b : ℝ) :
    fee a b * (fee a b + |a+b|) =
      max (-(kk (outer (ink E V a) (ink F W b))) / 3) 0 := by
  rw [fee_product, kk_ink]
  congr 1
  ring

theorem fee_pos_iff_kk_neg (E V a F W b : ℝ) :
    0 < fee a b ↔ kk (outer (ink E V a) (ink F W b)) < 0 := by
  have eq := fee_ink E V a F W b
  constructor
  · intro h
    have hpos := mul_pos h (add_pos_of_pos_of_nonneg h (abs_nonneg (a+b)))
    rw [eq, lt_max_iff] at hpos
    linarith only [hpos.resolve_right (lt_irrefl _)]
  · intro h
    by_contra! hn
    have hz := le_antisymm hn (fee_nonneg a b)
    rw [hz, zero_mul] at eq
    linarith only [eq, h, le_max_left (-(kk (outer (ink E V a) (ink F W b))) / 3) 0]

theorem equal_outer_different_fees :
    outer (ink 2 1 1) (ink 8 4 (-4)) = outer (ink 4 2 2) (ink 4 2 (-2)) ∧
    fee 1 (-4) = 1 ∧ fee 2 (-2) = 2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [outer, coords, ink] <;> ring
  · norm_num [fee]

#print axioms fee_product
#print axioms fee_ink
#print axioms fee_pos_iff_kk_neg
#print axioms equal_outer_different_fees
end GreenTensorFee
