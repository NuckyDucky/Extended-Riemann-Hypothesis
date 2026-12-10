import CylinderPlanimeter
import MinimalCompositumClosedWindows
import PrimeHornOutsideIn

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset PrimeHorn.Planimeter
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

/-- Counterclockwise for a positive height and width. The last edge closes to the origin. -/
def railRectangle (width height : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (width, 0)
  | 2 => (width, height)
  | _ => (0, height)

theorem closedArea_railRectangle (width height : ℝ) :
    closedArea (railRectangle width height) 3 = width * height := by
  norm_num [closedArea, sum_range_succ, edge, railRectangle]

/-- Horizontal coordinate change dF = exp(-u/2) du makes the signed cell rectangular. -/
def railWidth (l r : ℝ) : ℝ :=
  2 * (Real.exp (-l / 2) - Real.exp (-r / 2))

theorem railRectangle_eq_signed_cell_integral (height l r : ℝ) :
    closedArea (railRectangle (railWidth l r) height) 3 =
      ∫ u in l..r, height * Real.exp (-(1 / 2 : ℝ) * u) := by
  rw [closedArea_railRectangle, signed_cell_integral, railWidth]
  ring

/-- A sum of positive-height Green rectangles reads the original restricted field area exactly. -/
theorem closedPrimeArea_eq_rectangle_sum (U V : ℝ) :
    closedPrimeArea U V =
      ∑ m ∈ Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊,
        closedArea (railRectangle
          (railWidth (max U (min V (Real.log (m : ℝ))))
            (max U (min V (Real.log ((m + 1 : ℕ) : ℝ)))))
          (max (relativeNonsplitPrimeCellScore CommutatorField Upper m) 0)) 3 := by
  rw [← positiveArea_eq_closedPrimeArea]
  unfold positiveAreaCellSum
  apply sum_congr rfl
  intro m _
  rw [closedArea_railRectangle, railWidth]
  unfold clippedLogEndpoint
  ring_nf

/-- Direct straight-chord closure measures the area between the path and its chord.
Vertical jumps have zero horizontal width in the trapezoid sum. -/
theorem chord_area_eq_endpoint_trapezoid_sub_sum (u x : ℕ → ℝ) (n : ℕ) :
    closedArea (fun j ↦ (u j, x j)) n =
      (u n - u 0) * (x n + x 0) / 2 -
        ∑ j ∈ range n, (u (j+1) - u j) * (x j + x (j+1)) / 2 := by
  induction n with
  | zero => simp [closedArea, edge, mul_comm]
  | succ n ih =>
    simp only [closedArea, sum_range_succ, edge] at ih ⊢
    linarith only [ih]

/-- Separate signed net and the cancellation introduced across signs, using the
historical quaternion join function on the actual block increments. -/
theorem positive_sum_eq_join_add_net {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    (∑ j ∈ s, max (d j) 0) = PrimeHorn.joinCost s d + max (∑ j ∈ s, d j) 0 := by
  have hdiff : (∑ j ∈ s, max (d j) 0) - (∑ j ∈ s, max (-d j) 0) = ∑ j ∈ s, d j := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rcases le_total 0 (d j) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [PrimeHorn.joinCost, ← hdiff]
  rcases le_total (∑ j ∈ s, max (d j) 0) (∑ j ∈ s, max (-d j) 0) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- The unrectified signed area on one restricted field cell, with both ends clipped. -/
def signedRailCell (U V : ℝ) (m : ℕ) : ℝ :=
  closedArea (railRectangle
    (railWidth (clippedLogEndpoint U V m) (clippedLogEndpoint U V (m+1)))
    (relativeNonsplitPrimeCellScore CommutatorField Upper m)) 3

/-- The positive budget is the positive signed net plus the join of the signed cell areas. -/
theorem closedPrimeArea_eq_join_add_net (U V : ℝ) :
    let cells := Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊
    closedPrimeArea U V = PrimeHorn.joinCost cells (signedRailCell U V) +
      max (∑ m ∈ cells, signedRailCell U V m) 0 := by
  dsimp only
  rw [← positive_sum_eq_join_add_net, closedPrimeArea_eq_rectangle_sum]
  apply sum_congr rfl
  intro m _
  have hlog : Real.log (m:ℝ) ≤ Real.log ((m+1:ℕ):ℝ) := by
    cases m with
    | zero => norm_num
    | succ m => apply Real.log_le_log (by positivity); exact_mod_cast Nat.le_succ _
  have hclip : clippedLogEndpoint U V m ≤ clippedLogEndpoint U V (m+1) :=
    max_le_max_left _ (min_le_min_left _ hlog)
  have hw : 0 ≤ railWidth (clippedLogEndpoint U V m) (clippedLogEndpoint U V (m+1)) := by
    unfold railWidth
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hclip])))
  unfold signedRailCell
  rw [closedArea_railRectangle, closedArea_railRectangle]
  unfold clippedLogEndpoint at hw ⊢
  rw [mul_max_of_nonneg _ _ hw, mul_zero]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.closedArea_railRectangle
#print axioms FieldTarget.MinimalCompositum.railRectangle_eq_signed_cell_integral
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_eq_rectangle_sum
#print axioms FieldTarget.MinimalCompositum.chord_area_eq_endpoint_trapezoid_sub_sum
#print axioms FieldTarget.MinimalCompositum.positive_sum_eq_join_add_net
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_eq_join_add_net
