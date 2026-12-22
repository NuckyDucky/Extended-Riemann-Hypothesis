import Mathlib

/-! A finite weighted test may be selected after observing the residual. -/
namespace GreenAdaptiveTest
open Finset
variable {ι κ : Type*} (s : Finset ι) (h R B U : ι → ℝ)

theorem centered (hz : ∑ i ∈ s, h i * (R i - B i) = 0) :
    (∑ i ∈ s, h i * R i * U i) - (∑ i ∈ s, h i * B i * U i) =
      ∑ i ∈ s, h i * (R i - B i) * (U i - 1/2) := by
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul] at hz ⊢
  linarith

theorem bound (hh : ∀ i ∈ s, 0 ≤ h i) (hz : ∑ i ∈ s, h i * (R i - B i) = 0)
    (hu : ∀ i ∈ s, 0 ≤ U i ∧ U i ≤ 1) :
    |(∑ i ∈ s, h i * R i * U i) - (∑ i ∈ s, h i * B i * U i)| ≤
      1/2 * ∑ i ∈ s, h i * |R i - B i| := by
  rw [centered s h R B U hz, mul_comm (1/2:ℝ), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_mul, abs_of_nonneg (hh i hi)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hh i hi) (abs_nonneg _))
  exact abs_le.mpr (by constructor <;> linarith [(hu i hi).1, (hu i hi).2])

noncomputable def selector (R B : ι → ℝ) (i : ι) : ℝ :=
  if B i < R i then 1 else 0

theorem sharp (hh : ∀ i ∈ s, 0 ≤ h i) (hz : ∑ i ∈ s, h i * (R i - B i) = 0) :
    |(∑ i ∈ s, h i * R i * selector R B i) - (∑ i ∈ s, h i * B i * selector R B i)| =
      1/2 * ∑ i ∈ s, h i * |R i - B i| := by
  rw [centered s h R B _ hz, mul_sum]
  have pos : 0 ≤ ∑ i ∈ s, 1/2 * (h i * |R i - B i|) :=
    sum_nonneg fun i hi => mul_nonneg (by norm_num) (mul_nonneg (hh i hi) (abs_nonneg _))
  refine Eq.trans (congrArg abs ?_) (abs_of_nonneg pos)
  apply sum_congr rfl
  intro i _
  unfold selector
  split
  next hi => rw [abs_of_pos (sub_pos.mpr hi)]; ring
  next hi => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hi))]; ring

theorem partition [DecidableEq ι] (g : Finset κ) (cells : κ → Finset ι)
    (disj : (g : Set κ).PairwiseDisjoint cells) (cover : g.biUnion cells = s)
    (hh : ∀ i ∈ s, 0 ≤ h i)
    (means : ∀ j ∈ g, (∑ i ∈ cells j, h i * R i) = ∑ i ∈ cells j, h i * B i)
    (hu : ∀ i ∈ s, 0 ≤ U i ∧ U i ≤ 1) :
    |(∑ i ∈ s, h i * R i * U i) - (∑ i ∈ s, h i * B i * U i)| ≤
      1/2 * ∑ i ∈ s, h i * |R i - B i| := by
  refine bound s h R B U hh ?_ hu
  rw [← cover, sum_biUnion disj]
  exact sum_eq_zero fun j hj => by
    simp only [mul_sub, sum_sub_distrib, means j hj, sub_self]

#print axioms centered
#print axioms bound
#print axioms sharp
#print axioms partition
end GreenAdaptiveTest
