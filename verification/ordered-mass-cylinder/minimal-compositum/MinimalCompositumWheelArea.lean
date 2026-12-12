import CylinderWheelCountArea
import MinimalCompositumPlanimeter

namespace FieldTarget.MinimalCompositum
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset CylinderWheelCountArea
open scoped Classical
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

/-- Eligible primes in position order. Splitting upstairs supplies the fixed mark. -/
def wheelEvents (m : ℕ) : Events :=
  ((completelySplitPrimesInCell CommutatorField m).sort (· ≤ ·)).map
    (fun (p : ℕ) ↦ (Real.log (p:ℝ), if rationalPrimeSplitsCompletely Upper p then -2 else 1))

theorem actual_score_from_wheel_events (m : ℕ) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      8*((wheelEvents m).map (fun e => e.1*e.2)).sum := by
  let primes := completelySplitPrimesInCell CommutatorField m
  have hB : Module.finrank ℚ CommutatorField = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  unfold relativeNonsplitPrimeCellScore relativeNonsplitPrimeCellMass wheelEvents
  rw [upper_finrank,hB,List.map_map, ← List.sum_toFinset _ (primes.sort_nodup (· ≤ ·)),
    primes.sort_toFinset, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : rationalPrimeSplitsCompletely Upper p <;> simp [h] <;> ring

/-- Apply any certified minimum of the signed count walk directly to the
field's own positive reading on a rail cell of nonnegative width. -/
theorem field_positive_wheel_bound (m : ℕ) (floor left right width : ℝ)
    (hw : 0 ≤ width) (h : aboveFloor floor left 0 right (wheelEvents m)) :
    width * max (relativeNonsplitPrimeCellScore CommutatorField Upper m) 0 ≤
      width * max (8*(((wheelEvents m).map Prod.snd).sum*right - floor*(right-left))) 0 := by
  rw [actual_score_from_wheel_events]
  exact positive_rail_cell_bound _ _ _ _ _ hw h

/-- Sum the bounds on the field's own positive area, retaining clipping at
both ends of the log window. -/
theorem closedPrimeArea_le_wheel_count (U V : ℝ) (floor left right : ℕ → ℝ)
    (h : ∀ m ∈ Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊,
      aboveFloor (floor m) (left m) 0 (right m) (wheelEvents m)) :
    closedPrimeArea U V ≤ ∑ m ∈ Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊,
      railWidth (clippedLogEndpoint U V m) (clippedLogEndpoint U V (m+1)) *
        max (8*(((wheelEvents m).map Prod.snd).sum*right m - floor m*(right m-left m))) 0 := by
  rw [closedPrimeArea_eq_rectangle_sum]
  apply sum_le_sum
  intro m hm
  rw [closedArea_railRectangle]
  have hlog : Real.log (m:ℝ) ≤ Real.log ((m+1:ℕ):ℝ) := by
    cases m with
    | zero => norm_num
    | succ m => apply Real.log_le_log (by positivity); exact_mod_cast Nat.le_succ _
  have hclip : clippedLogEndpoint U V m ≤ clippedLogEndpoint U V (m+1) :=
    max_le_max_left _ (min_le_min_left _ hlog)
  apply field_positive_wheel_bound _ _ _ _ _ _ (h m hm)
  unfold clippedLogEndpoint at hclip
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hclip])))

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.actual_score_from_wheel_events
#print axioms FieldTarget.MinimalCompositum.field_positive_wheel_bound
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_le_wheel_count
