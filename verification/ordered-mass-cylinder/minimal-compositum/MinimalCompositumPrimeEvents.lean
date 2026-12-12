import MinimalCompositumUnboundedPrimes
import MinimalCompositumClosedWindows

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical

noncomputable section

private theorem cell_sum (a : ℕ → ℝ) (m : ℕ) :
    ∑ p ∈ cellIndices m, a p =
      (∑ p ∈ range (m+1), a p) - ∑ p ∈ range (m/2+1), a p := by
  have h : cellIndices m = Ico (m/2+1) (m+1) := by
    ext p
    simp only [cellIndices, mem_filter, mem_range, mem_Ico]
    omega
  rw [h, sum_Ico_eq_sub _ (by omega)]

/-- A prime enters at its index and leaves at twice its index. -/
theorem historicalCellScore_change {m : ℕ} (hm : 46 ≤ m) :
    relativeNonsplitPrimeCellScore CommutatorField Upper (m+1) - relativeNonsplitPrimeCellScore CommutatorField Upper m =
      relativeGoodPrimeScore CommutatorField Upper (m+1) -
        (if 2 ∣ m+1 then relativeGoodPrimeScore CommutatorField Upper ((m+1)/2) else 0) := by
  rw [relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 (by omega : 46 ≤ m+1),
    relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 hm, cell_sum, cell_sum]
  by_cases he : 2 ∣ m+1
  · have hd : (m+1)/2 = m/2+1 := by omega
    rw [ite_eq_left he, hd, sum_range_succ _ (m+1), sum_range_succ _ (m/2+1)]
    ring
  · have hd : (m+1)/2 = m/2 := by omega
    rw [ite_eq_right he, hd, sum_range_succ _ (m+1)]
    ring

/-- Infinitely far out the actual signed cell score drops by the full common-split weight. -/
theorem exists_historical_downward_jump_gt (M : ℕ) :
    ∃ p > M, p.Prime ∧ p % 12 = 1 ∧ rationalPrimeSplitsCompletely Upper p ∧
      relativeNonsplitPrimeCellScore CommutatorField Upper p -
        relativeNonsplitPrimeCellScore CommutatorField Upper (p-1) = -16 * Real.log p := by
  obtain ⟨p,hpM,hp,_,hm,hs,_,hscore⟩ := exists_upper_split_cylinder_prime_gt (max M 47)
  have h47 : 47 ≤ p := (le_max_right _ _).trans hpM.le
  have eq := historicalCellScore_change (m := p-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), ite_eq_right (by omega : ¬2 ∣ p), sub_zero] at eq
  exact ⟨p,(le_max_left _ _).trans_lt hpM,hp,hm,hs,eq.trans hscore⟩

/-- The logarithm of the positive part of the prime-product excess. -/
def positiveLogRatio (m : ℕ) : ℝ := Real.log (max 1 (cellPrimeProductRatio m))

private theorem endpoint_weight {a b m : ℕ} (ha : 0 < a) (hm : a ≤ m) (hb : m ≤ b) :
    Real.exp (-(max (Real.log a) (min (Real.log b) (Real.log m))) / 2) =
      (Real.sqrt (m : ℝ))⁻¹ := by
  have ham := Real.log_le_log (Nat.cast_pos.mpr ha : (0:ℝ)<a) (Nat.cast_le.mpr hm)
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (ha.trans_le hm)
  have hmb := Real.log_le_log hp (Nat.cast_le.mpr hb)
  rw [min_eq_right hmb, max_eq_right ham, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← Real.exp_neg]
  congr 1
  ring

private theorem jump_sum (a w : ℕ → ℝ) {l r : ℕ} (hlr : l ≤ r) :
    ∑ m ∈ Ico l r, a m * (w m-w (m+1)) =
      a l*w l - a r*w r + ∑ m ∈ Ico l r, (a (m+1)-a m)*w (m+1) := by
  induction r, hlr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [sum_Ico_succ_top hr, sum_Ico_succ_top hr, ih]
    ring

/-- Exact integer-endpoint formula. Only changes of the positive logarithm contribute to
the sum, so consecutive cells with identical prime products telescope automatically. -/
theorem area_eq_endpoint_and_jump_sum {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    closedPrimeArea (Real.log a) (Real.log b) =
      16 * (positiveLogRatio a / Real.sqrt a - positiveLogRatio b / Real.sqrt b +
        ∑ m ∈ Ico a b, (positiveLogRatio (m+1) - positiveLogRatio m) / Real.sqrt (m+1:ℕ)) := by
  have ha' : (0:ℝ)<a := Nat.cast_pos.mpr ha
  have hb' : (0:ℝ)<b := Nat.cast_pos.mpr (ha.trans_le hab)
  rw [closedPrimeArea, Real.exp_log ha', Real.exp_log hb', Nat.floor_natCast, Nat.ceil_natCast]
  simp only [div_eq_mul_inv]
  congr 1
  trans ∑ m ∈ Ico a b, positiveLogRatio m * ((Real.sqrt (m:ℝ))⁻¹-(Real.sqrt (m+1:ℕ))⁻¹)
  · apply sum_congr rfl
    intro m hm
    obtain ⟨hl,hr⟩ := mem_Ico.mp hm
    simpa only [positiveLogRatio, ← div_eq_mul_inv] using
      congrArg (fun w ↦ positiveLogRatio m * w)
        (congrArg₂ (· - ·) (endpoint_weight ha hl hr.le)
          (endpoint_weight ha (by omega : a ≤ m+1) (by omega : m+1 ≤ b)))
  · exact jump_sum positiveLogRatio (fun n ↦ (Real.sqrt (n:ℝ))⁻¹) hab

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.historicalCellScore_change
#print axioms FieldTarget.MinimalCompositum.exists_historical_downward_jump_gt
#print axioms FieldTarget.MinimalCompositum.area_eq_endpoint_and_jump_sum
