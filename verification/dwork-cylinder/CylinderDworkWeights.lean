import Mathlib

/-! Exact comparison of the arithmetic weights in Rubinstein's reading guide,
version 1 (12 Dec 2026), pp. 5, 12, 16. These are scalar identities, not
a replacement for either divisibility theorem. -/

namespace FieldTarget.DworkCylinder
noncomputable section

def dwork (p : ℝ) : ℝ := (p - 1) / p^2
def cm (p : ℝ) : ℝ := p / (p^2 - 1)
def undo (p : ℝ) : ℝ := p^2 / (p - 1)

theorem undo_pos {p : ℝ} (hp : 2 ≤ p) : 0 < undo p := by
  unfold undo
  exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)

theorem dwork_undo {p : ℝ} (hp : 2 ≤ p) : dwork p * undo p = 1 := by
  have h : p ≠ 0 := by linarith
  have h' : p - 1 ≠ 0 := by linarith
  unfold dwork undo
  field_simp

theorem undo_le {p : ℝ} (hp : 2 ≤ p) : undo p ≤ 2*p := by
  unfold undo
  apply (div_le_iff₀ (show 0 < p-1 by linarith)).mpr
  nlinarith [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ p-2 by linarith)]

theorem undo_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    undo x ≤ undo y := by
  have hy : 2 ≤ y := hx.trans hxy
  have h₁ : 0 < x-1 := by linarith
  have h₂ : 0 < y-1 := by linarith
  have h₃ : 0 ≤ x*y-x-y := by
    nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ y-1 by linarith)]
  unfold undo
  apply (div_le_div_iff₀ h₁ h₂).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) h₃]

theorem cm_difference {p : ℝ} (hp : 2 ≤ p) :
    cm p - dwork p = 1/p^2 + 1/(p*(p^2-1)) := by
  have h : p ≠ 0 := by linarith
  have h' : p^2-1 ≠ 0 := by nlinarith [sq_nonneg (p-2)]
  unfold cm dwork
  field_simp; ring

/-- The guide compares these rates per derivative/factor, not their distinct
multiplicity constructions. The scalar discrepancy is positive and O(p⁻²). -/
theorem cm_difference_bound {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ cm p - dwork p ∧ cm p - dwork p ≤ 2/p^2 := by
  rw [cm_difference hp]
  have hp0 : 0 < p := by linarith
  have hq : 0 < p^2-1 := by nlinarith [sq_nonneg (p-2)]
  have h : p ≤ p^2-1 := by nlinarith [sq_nonneg (p-2)]
  have hd : p^2 ≤ p*(p^2-1) := by
    nlinarith only [mul_le_mul_of_nonneg_left h hp0.le]
  have hle : 1/(p*(p^2-1)) ≤ 1/p^2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hp0) hd
  constructor
  · positivity
  · calc
      1/p^2 + 1/(p*(p^2-1)) ≤ 1/p^2 + 1/p^2 := add_le_add le_rfl hle
      _ = 2/p^2 := by ring

/-- Compare both rates on exactly the same finite marked sample.
This makes no claim that Alpöge and Dwork select the same primes. -/
theorem same_sample_error {ι : Type*} (S : Finset ι)
    (p a : ι → ℝ) (hp : ∀ i ∈ S, 2 ≤ p i) :
    |(∑ i ∈ S, a i * cm (p i)) - (∑ i ∈ S, a i * dwork (p i))| ≤
      ∑ i ∈ S, |a i| * (2 / (p i)^2) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (cm_difference_bound (hp i hi)).1]
  exact mul_le_mul_of_nonneg_left (cm_difference_bound (hp i hi)).2 (abs_nonneg _)

end
end FieldTarget.DworkCylinder

#print axioms FieldTarget.DworkCylinder.undo_pos
#print axioms FieldTarget.DworkCylinder.dwork_undo
#print axioms FieldTarget.DworkCylinder.undo_le
#print axioms FieldTarget.DworkCylinder.undo_mono
#print axioms FieldTarget.DworkCylinder.cm_difference
#print axioms FieldTarget.DworkCylinder.cm_difference_bound
#print axioms FieldTarget.DworkCylinder.same_sample_error
