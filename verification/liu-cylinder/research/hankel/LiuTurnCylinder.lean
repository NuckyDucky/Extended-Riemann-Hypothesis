import LiuTurnGap

/-! Follow the unnormalized derivative leg as the real paint strength t
varies. Keep the anchor, field and truncation fixed throughout the sweep. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion.Turn
open Complex Set Filter Topology MeasureTheory StripCover AreaReview
open AreaReview.Scale
open scoped ComplexConjugate

def leg (p d : ℂ) (t : ℝ) : ℂ := d + 2*(t:ℂ)*p
def square (p d : ℂ) (t : ℝ) : ℝ := ‖leg p d t‖^2
def back (p d : ℂ) : ℝ := -(d / p).re

theorem sweep_velocity (p d : ℂ) (t : ℝ) :
    HasDerivAt (leg p d) (2*p) t := by
  have h := ((((hasDerivAt_id' t).ofReal_comp.const_mul (2:ℂ)).mul_const p).const_add d)
  simp only [Complex.ofReal_one,mul_one] at h
  exact h

theorem sweep_spin (p d : ℂ) (t : ℝ) :
    spin (leg p d t) (2*p) = spin d (2*p) := by
  norm_num [spin,leg,Complex.mul_im,Complex.mul_re]
  ring

theorem dot_eq_back (p d : ℂ) : radial d p = -back p d * ‖p‖^2 := by
  by_cases h : p = 0
  · simp [h,radial]
  rw [back,neg_neg,Complex.sq_norm,Complex.div_re,← add_div,div_mul_cancel₀ _ (normSq_pos.mpr h).ne']
  simp only [radial,Complex.mul_re,conj_re,conj_im]
  ring

theorem sweep_rate (p d : ℂ) (t : ℝ) :
    deriv (square p d) t = 4 * ‖p‖^2 * (2*t - back p d) := by
  unfold square
  rw [(sq_change (sweep_velocity p d t)).deriv]
  have h := dot_eq_back p d
  norm_num [radial,leg,Complex.mul_re,Complex.mul_im,Complex.sq_norm,normSq_apply] at h ⊢
  linear_combination 4 * h

theorem sweep_change (p d : ℂ) (t : ℝ) :
    square p d t - square p d 0 = 4 * ‖p‖^2 * t * (t - back p d) := by
  have h := dot_eq_back p d
  norm_num [radial,square,leg,Complex.mul_re,Complex.mul_im,Complex.sq_norm,normSq_apply] at h ⊢
  linear_combination 4 * t * h

/-- The rate vanishes halfway to the return. Equality of the two lengths
occurs at the return itself. The minimum can be positive or zero. -/
theorem halfway (p d : ℂ) (hp : p ≠ 0) (t : ℝ) :
    square p d (back p d) = square p d 0 ∧
    (deriv (square p d) t = 0 ↔ t = back p d/2) ∧
    square p d t - square p d (back p d/2) =
      4*‖p‖^2*(t-back p d/2)^2 := by
  have hn : 0 < 4*‖p‖^2 := by have := norm_pos_iff.mpr hp; positivity
  refine ⟨sub_eq_zero.mp (by rw [sweep_change]; ring),?_,?_⟩
  · rw [sweep_rate,mul_eq_zero,or_iff_right hn.ne']
    constructor <;> intro h <;> linarith
  · linear_combination sweep_change p d t - sweep_change p d (back p d/2)

variable (K : Type) [Field K] [NumberField K]

/-- The derivative leg is still shorter than it was at t=0, but its squared
length is now increasing in t. Neither boundary is counted. -/
def recovering (n : ℕ) (C : ℝ) (j : ℕ) : Set ℂ :=
  {w ∈ contractingCenters K n C j |
    0 < deriv (square (paired K j w) (deriv (paired K j) w)) C}

theorem contracts_iff (n : ℕ) {C : ℝ} (hc : 0 < C) (j : ℕ) (w : ℂ) :
    w ∈ contractingCenters K n C j ↔ w ∈ rightBox n ∧ Scale.slope K j w < -C := by
  rw [← same_centers, ← same_points K n hc, misaligned_eq K n hc.le]
  rfl

theorem recovering_iff (n : ℕ) {C : ℝ} (hc : 0 < C) (j : ℕ) (w : ℂ) :
    w ∈ recovering K n C j ↔
      w ∈ rightBox n ∧ -2*C < Scale.slope K j w ∧ Scale.slope K j w < -C := by
  simp only [recovering,mem_ofPred_eq,contracts_iff K n hc,sweep_rate]
  constructor
  · rintro ⟨⟨hw,hs⟩,hr⟩
    rw [back,← slope_at K (rightBox_subset hw)] at hr
    have hl := pos_of_mul_pos_right hr (by positivity)
    exact ⟨hw,by linarith only [hl],hs⟩
  · rintro ⟨hw,hl,hs⟩
    refine ⟨⟨hw,hs⟩,?_⟩
    have hp : paired K j w ≠ 0 := by
      intro hz
      rw [slope_at K (rightBox_subset hw),hz,div_zero,Complex.zero_re] at hs
      linarith
    have := norm_pos_iff.mpr hp
    rw [back,← slope_at K (rightBox_subset hw)]
    exact mul_pos (by positivity) (by linarith only [hl])

/-- Even at twice the paint strength these sites have already left
the contraction set. -/
theorem no_double (n : ℕ) {C : ℝ} (hc : 0 < C) (j : ℕ) :
    Disjoint (recovering K n C j) (contractingCenters K n (2*C) j) := by
  apply Set.disjoint_left.mpr
  intro w hw hv
  have h := ((recovering_iff K n hc j w).mp hw).2.1
  have h' := ((contracts_iff K n (by positivity : 0 < 2*C) j w).mp hv).2
  linarith

end FieldTarget.PaintBlock.Motion.Turn
end
#print axioms FieldTarget.PaintBlock.Motion.Turn.halfway
#print axioms FieldTarget.PaintBlock.Motion.Turn.recovering_iff
