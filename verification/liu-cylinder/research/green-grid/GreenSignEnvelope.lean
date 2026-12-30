import GreenSignPrice

namespace GreenSignEnvelope
open Finset GreenPrimeTest GreenWindowTensor GreenBalanceTransfer GreenWaveCell
open PrimeHorn PrimeHorn.AllRanks GreenPreviousSigns
variable (u v : ℝ) (W : History)

theorem slope_unit : |slope u v| ≤ 1 := by
  have hx := abs_net u v
  rcases ((abs_nonneg _).trans hx).eq_or_lt with he|hp
  · simp [GreenBalanceTransfer.slope, ← he]
  rw [GreenBalanceTransfer.slope, abs_div, abs_of_pos hp]
  exact (div_le_one hp).mpr hx

theorem signed (k : ℕ) : |witness u v k| = witness u v k * orient k := by
  obtain ⟨hl,hr⟩ := abs_le.mp (slope_unit u v)
  unfold witness orient
  split
  · rw [abs_of_nonneg (by linarith), mul_one]
  · rw [abs_of_nonpos (by linarith), mul_neg_one]

theorem expand :
    R u v W = ∑ k ∈ s u v, m u v k * witness u v k * label W k := by
  rw [R, centered u v _ (probe_centered u v W)]
  simp only [probe, mul_sub, sum_sub_distrib, ← sum_mul]
  have he := is_centered u v
  unfold center at he
  rw [he, zero_mul, sub_zero]

theorem exact_fit : fit u v = ∑ k ∈ s u v, m u v k * |witness u v k| := by
  rw [← (optimal u v).1, GreenPrimeTest.read]
  refine sum_congr rfl fun k _ => ?_
  rw [← (sign_cell u v k).1, signed]
  ring

theorem envelope : |R u v W| ≤ fit u v := by
  rw [expand, exact_fit]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ => ?_)
  have hp : 0 ≤ m u v k := mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg hp, label]
  split <;> simp

theorem area_bound (P : PlaceChoices) (hu : 0 ≤ u) (hv : u ≤ v) :
    |R u v W| ≤ 4 * area P u v :=
  (envelope u v W).trans (by linarith only [(sandwich P hu hv).2])

theorem gap :
    fit u v - R u v W = ∑ k ∈ s u v,
      if orient k = label W k then 0 else 2 * m u v k * |witness u v k| := by
  rw [exact_fit, expand, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [signed]
  unfold orient label
  split_ifs <;> norm_num at * <;> ring

theorem error_bound : |fit u v - R u v W| ≤ 4 * wrong u v W := by
  have le := (le_abs_self _).trans (envelope u v W)
  rw [abs_of_nonneg (sub_nonneg.mpr le), gap, wrong, mul_sum]
  refine sum_le_sum fun k _ => ?_
  split
  · simp
  · have hp : 0 ≤ m u v k := mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)
    have hw : |witness u v k| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have ho : |orient k| = 1 := by unfold orient; split <;> simp
      linarith only [ho, slope_unit u v]
    linarith only [mul_le_mul_of_nonneg_left hw hp]

#print axioms slope_unit
#print axioms signed
#print axioms expand
#print axioms exact_fit
#print axioms envelope
#print axioms area_bound
#print axioms gap
#print axioms error_bound
end GreenSignEnvelope
