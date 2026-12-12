import MinimalCompositumPlanimeter
import MinimalCompositumPrimeEvents

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture Finset
open private cell_sum endpoint_weight from MinimalCompositumPrimeEvents
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

private def inverseSqrt (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹

/-- Weighted prefix at integer cutoff `m`, with each prime placed at `scale * p`.
Scale one records entries and scale two records exits, using the same arithmetic weight. -/
def weightedPrimePrefix (scale m : ℕ) : ℝ :=
  2 * ∑ p ∈ range (m / scale + 1), relativeGoodPrimeScore CommutatorField Upper p *
    (inverseSqrt (p * scale) - inverseSqrt m)

/-- The two-scale primitive of the signed dyadic reading. -/
def twoScalePrimePrefix (m : ℕ) : ℝ := weightedPrimePrefix 1 m - weightedPrimePrefix 2 m

private theorem weightedPrimePrefix_step {scale : ℕ} (hs : 0 < scale) (m : ℕ) :
    weightedPrimePrefix scale (m + 1) - weightedPrimePrefix scale m =
      (∑ p ∈ range (m / scale + 1), relativeGoodPrimeScore CommutatorField Upper p) *
        (2 * (inverseSqrt m - inverseSqrt (m + 1))) := by
  let weight : ℕ → ℝ := relativeGoodPrimeScore CommutatorField Upper
  have hsubset : range (m / scale + 1) ⊆ range ((m + 1) / scale + 1) :=
    range_subset_range.mpr (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_succ m)))
  have hsame :
      (∑ p ∈ range (m / scale + 1), weight p * (inverseSqrt (p * scale) - inverseSqrt (m + 1))) =
        ∑ p ∈ range ((m + 1) / scale + 1), weight p * (inverseSqrt (p * scale) - inverseSqrt (m + 1)) := by
    apply sum_subset hsubset
    intro p hp hpOld
    have hpNew : p ≤ (m + 1) / scale := by have := mem_range.mp hp; omega
    have hpLate : ¬ p ≤ m / scale := by intro h; exact hpOld (mem_range.mpr (by omega))
    have hmUpper := (Nat.le_div_iff_mul_le hs).mp hpNew
    have hmLower : ¬p * scale ≤ m := fun h ↦ hpLate ((Nat.le_div_iff_mul_le hs).mpr h)
    have heq : p * scale = m + 1 := by omega
    rw [heq, sub_self, mul_zero]
  change 2 * (∑ p ∈ range ((m + 1) / scale + 1), weight p *
      (inverseSqrt (p * scale) - inverseSqrt (m + 1))) -
    2 * (∑ p ∈ range (m / scale + 1), weight p * (inverseSqrt (p * scale) - inverseSqrt m)) = _
  rw [← hsame, ← mul_sub, ← sum_sub_distrib]
  have hsum :
      (∑ p ∈ range (m / scale + 1),
        (weight p * (inverseSqrt (p * scale) - inverseSqrt (m + 1)) -
          weight p * (inverseSqrt (p * scale) - inverseSqrt m))) =
      (∑ p ∈ range (m / scale + 1), weight p) * (inverseSqrt m - inverseSqrt (m + 1)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    ring
  rw [hsum]
  simp only [weight]
  ring

private theorem twoScalePrimePrefix_step {m : ℕ} (hm : 46 ≤ m) :
    twoScalePrimePrefix (m + 1) - twoScalePrimePrefix m =
      relativeNonsplitPrimeCellScore CommutatorField Upper m *
        (2 * (inverseSqrt m - inverseSqrt (m + 1))) := by
  simp only [twoScalePrimePrefix]
  rw [sub_sub_sub_comm, weightedPrimePrefix_step Nat.one_pos,
    weightedPrimePrefix_step (by decide : 0 < 2), Nat.div_one,
    relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 hm, cell_sum, sub_mul]

private theorem signedRailCell_eq_twoScalePrimePrefix_step {a b m : ℕ}
    (ha : 46 ≤ a) (hm : m ∈ Ico a b) :
    signedRailCell (Real.log a) (Real.log b) m = twoScalePrimePrefix (m + 1) - twoScalePrimePrefix m := by
  obtain ⟨ham, hmb⟩ := mem_Ico.mp hm
  have haPos : 0 < a := by omega
  have hleft := endpoint_weight haPos ham hmb.le
  have hright := endpoint_weight haPos (ham.trans (Nat.le_succ m)) (by omega : m + 1 ≤ b)
  rw [signedRailCell, closedArea_railRectangle, railWidth, twoScalePrimePrefix_step (ha.trans ham)]
  unfold clippedLogEndpoint inverseSqrt
  rw [hleft, hright]
  exact mul_comm _ _

/-- The signed Green area on the exact integer window is the increment of the weighted prefix
at scales one and two. The same expression covers even and odd endpoints. -/
theorem signedRailNet_eq_twoScalePrimePrefix {a b : ℕ} (ha : 46 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Ico a b, signedRailCell (Real.log a) (Real.log b) m) =
      twoScalePrimePrefix b - twoScalePrimePrefix a := by
  calc
    _ = ∑ m ∈ Ico a b, (twoScalePrimePrefix (m + 1) - twoScalePrimePrefix m) :=
      sum_congr rfl (fun _ hm ↦ signedRailCell_eq_twoScalePrimePrefix_step ha hm)
    _ = _ := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

/-- The positive-net component of the actual Green budget expressed at the two endpoints. -/
theorem railBudgets_positiveNet_eq_twoScalePrimePrefix {a b : ℕ} (ha : 46 ≤ a) (hab : a ≤ b) :
    (railBudgets (Real.log a) (Real.log b)).2 =
      max (twoScalePrimePrefix b - twoScalePrimePrefix a) 0 := by
  have haPos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hbPos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  simp only [railBudgets, Real.exp_log haPos, Real.exp_log hbPos, Nat.floor_natCast, Nat.ceil_natCast,
    signedRailNet_eq_twoScalePrimePrefix ha hab]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.signedRailNet_eq_twoScalePrimePrefix
#print axioms FieldTarget.MinimalCompositum.railBudgets_positiveNet_eq_twoScalePrimePrefix
