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

/-- Positive mass for a partition of a window. The first term is cancellation within
blocks and the second is the extra cancellation upon joining the signed block readings. -/
theorem block_positive_eq_inside_join_net {ι : Type*} (s : Finset ι) (P N : ι → ℝ) :
    (∑ j ∈ s, P j) = (∑ j ∈ s, min (P j) (N j)) +
      PrimeHorn.joinCost s (fun j ↦ P j - N j) + max (∑ j ∈ s, (P j - N j)) 0 := by
  rw [add_assoc, ← positive_sum_eq_join_add_net, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_total (P j) (N j) with h | h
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

/-- Join cost and positive net of the actual restricted signed cell areas. -/
def railBudgets (U V : ℝ) : ℝ × ℝ :=
  let cells := Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊
  (PrimeHorn.joinCost cells (signedRailCell U V), max (∑ m ∈ cells, signedRailCell U V m) 0)

private theorem rail_budget_sum (U V : ℝ) :
    closedPrimeArea U V = (railBudgets U V).1 + (railBudgets U V).2 :=
  closedPrimeArea_eq_join_add_net U V

private theorem rail_budgets_nonneg (U V : ℝ) :
    0 ≤ (railBudgets U V).1 ∧ 0 ≤ (railBudgets U V).2 := by
  refine ⟨?_, le_max_right _ _⟩
  unfold railBudgets PrimeHorn.joinCost
  exact le_min (sum_nonneg fun _ _ => le_max_right _ _) (sum_nonneg fun _ _ => le_max_right _ _)

/-- Both readings must be small on the same arbitrarily late windows.
Halving the requested exponent absorbs the sum of the two allowances. -/
theorem cofinalArea_iff_simultaneous_rail_budgets :
    CofinalPositiveCellArea (relativeNonsplitPrimeCellScore CommutatorField Upper) ↔
      ∀ η : ℝ, 0 < η → η < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
        (railBudgets U ((1+δ)*U)).1 ≤ Real.exp (η*U) ∧
        (railBudgets U ((1+δ)*U)).2 ≤ Real.exp (η*U) := by
  constructor
  · intro area η hη hη'
    obtain ⟨δ,hd,good⟩ := area η hη hη'
    refine ⟨δ,hd,?_⟩
    intro t
    obtain ⟨U,hUt,hU,h⟩ := good t
    rw [positiveArea_eq_closedPrimeArea, rail_budget_sum] at h
    obtain ⟨hj,hn⟩ := rail_budgets_nonneg U ((1+δ)*U)
    exact ⟨U,hUt,hU,by linarith only [h,hn],by linarith only [h,hj]⟩
  · intro both η hη hη'
    obtain ⟨δ,hd,good⟩ := both (η/2) (by linarith) (by linarith)
    refine ⟨δ,hd,?_⟩
    intro t
    obtain ⟨U,hUt,hU,hj,hn⟩ := good (max t (2/η))
    refine ⟨U,(le_max_left _ _).trans hUt,hU,?_⟩
    have hstart := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hUt)
    have two : 2 ≤ Real.exp (η/2*U) := by nlinarith only [Real.add_one_le_exp (η/2*U),hstart]
    rw [positiveArea_eq_closedPrimeArea, rail_budget_sum]
    calc _ ≤ 2*Real.exp (η/2*U) := by linarith only [hj,hn]
         _ ≤ Real.exp (η/2*U)*Real.exp (η/2*U) :=
           mul_le_mul_of_nonneg_right two (Real.exp_nonneg _)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Six projected areas of the (S,D,D,−D) quaternion window, in coordinate order.
A common pointwise normalization is absorbed into S and D. -/
theorem normalLine_quaternion_areas (S D : ℕ → ℝ) (n : ℕ) :
    let area (x y : ℕ → ℝ) := closedArea (fun j => (x j,y j)) n
    let negD (j : ℕ) := -D j
    let A := area S D
    (area S D, area S D, area S negD, area D D, area D negD, area D negD) =
      (A,A,-A,0,0,0) := by
  have hr := reflected_area (fun j => (S j,D j)) n
  have hdd := closedArea_linear 0 1 0 1 (fun j => (S j,D j)) n
  have hdn := closedArea_linear 0 1 0 (-1) (fun j => (S j,D j)) n
  simp [lin] at hr hdd hdn
  simp only [hr,hdd,hdn]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.closedArea_railRectangle
#print axioms FieldTarget.MinimalCompositum.railRectangle_eq_signed_cell_integral
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_eq_rectangle_sum
#print axioms FieldTarget.MinimalCompositum.chord_area_eq_endpoint_trapezoid_sub_sum
#print axioms FieldTarget.MinimalCompositum.positive_sum_eq_join_add_net
#print axioms FieldTarget.MinimalCompositum.block_positive_eq_inside_join_net
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_eq_join_add_net
#print axioms FieldTarget.MinimalCompositum.cofinalArea_iff_simultaneous_rail_budgets
#print axioms FieldTarget.MinimalCompositum.normalLine_quaternion_areas
