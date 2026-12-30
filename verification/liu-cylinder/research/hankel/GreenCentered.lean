import GreenJoin

/-! A finite bound for the cost of joining signed cells. Each pulse may
occupy any fraction of a cell, with overlapping pulses allowed. -/
namespace GreenCentered
open Finset
noncomputable section
variable {ι κ : Type*}

def residual (s : Finset ι) (h d : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |d i - (∑ j ∈ s, d j) * h i / (∑ j ∈ s, h j)|) / 2

theorem cost_le_residual (s : Finset ι) (h d : ι → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i) (ht : 0 < ∑ i ∈ s, h i) :
    GreenJoin.cost s d ≤ residual s h d := by
  let D := ∑ i ∈ s, d i
  let T := ∑ i ∈ s, h i
  have mass : ∑ i ∈ s, |D * h i / T| = |D| := by
    calc
      _ = ∑ i ∈ s, |D| * h i / T := by
        apply sum_congr rfl
        intro i hi
        rw [abs_div, abs_mul, abs_of_nonneg (hh i hi), abs_of_pos (show 0 < T from ht)]
      _ = |D| := by
        rw [← sum_div, ← mul_sum]
        exact mul_div_cancel_right₀ _ ht.ne'
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply sub_le_iff_le_add.mpr
  change ∑ i ∈ s, |d i| ≤ (∑ i ∈ s, |d i - D * h i / T|) + |D|
  rw [← mass, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simpa only [sub_add_cancel] using abs_add_le (d i - D * h i / T) (D * h i / T)

theorem pulse_bound (s : Finset ι) (h w : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, h i) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ h i) :
    (∑ i ∈ s, |w i - (∑ j ∈ s, w j) * h i / (∑ j ∈ s, h j)|) ≤
      2 * (∑ i ∈ s, w i) * (1 - (∑ i ∈ s, w i) / (∑ i ∈ s, h i)) := by
  let T := ∑ i ∈ s, h i
  let W := ∑ i ∈ s, w i
  have w0 : 0 ≤ W := sum_nonneg fun i hi => (hw i hi).1
  have wT : W ≤ T := sum_le_sum fun i hi => (hw i hi).2
  have r0 : 0 ≤ W/T := div_nonneg w0 ht.le
  have r1 : 0 ≤ 1-W/T := sub_nonneg.mpr ((div_le_one ht).mpr wT)
  calc
    _ ≤ ∑ i ∈ s, (w i * (1-W/T) + (h i-w i) * (W/T)) := by
      apply sum_le_sum
      intro i hi
      change |w i - W * h i / T| ≤ _
      rw [show w i - W * h i / T = w i * (1-W/T) - (h i-w i) * (W/T) by ring]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (mul_nonneg (hw i hi).1 r1),
            abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hw i hi).2) r0)])
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib]
      change W * (1-W/T) + (T-W) * (W/T) = 2 * W * (1-W/T)
      have hT : T ≠ 0 := ht.ne'
      field_simp
      ring

theorem centered (s : Finset ι) (r : Finset κ) (h : ι → ℝ) (w : κ → ι → ℝ)
    (c : κ → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) (ht : 0 < ∑ i ∈ s, h i)
    (hw : ∀ p ∈ r, ∀ i ∈ s, 0 ≤ w p i ∧ w p i ≤ h i) :
    let d := fun i => ∑ p ∈ r, c p * w p i
    let W := fun p => ∑ i ∈ s, w p i
    let T := ∑ i ∈ s, h i
    GreenJoin.cost s d ≤ residual s h d ∧
      residual s h d ≤ ∑ p ∈ r, |c p| * W p * (1-W p/T) := by
  intro d W T
  refine ⟨cost_le_residual s h d hh ht, ?_⟩
  have total : ∑ i ∈ s, d i = ∑ p ∈ r, c p * W p := by
    simp only [d, W, mul_sum]
    rw [sum_comm]
  unfold residual
  rw [total, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ i ∈ s, ∑ p ∈ r, |c p| * |w p i - W p * h i / T| := by
      apply sum_le_sum
      intro i _
      change |d i - (∑ p ∈ r, c p * W p) * h i / T| ≤ _
      rw [show d i - (∑ p ∈ r, c p * W p) * h i / T =
          ∑ p ∈ r, c p * (w p i - W p * h i / T) by
            unfold d
            rw [sum_mul, sum_div, ← sum_sub_distrib]
            apply sum_congr rfl
            intro p _
            ring]
      simp only [← abs_mul]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro p hp
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (pulse_bound s h (w p) ht (hw p hp)) (abs_nonneg (c p))).trans_eq ?_
      change |c p| * (2 * W p * (1-W p/T)) = _
      ring

#print axioms cost_le_residual
#print axioms pulse_bound
#print axioms centered
end
end GreenCentered
