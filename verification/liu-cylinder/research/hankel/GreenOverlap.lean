import GreenJoin

/-! Overlapping observations of the same signed atoms. -/
namespace GreenOverlap
open Finset GreenJoin

variable {ι κ : Type*}

/-- Assign each atom a nonnegative share in every group. The groups may
overlap, but each atom must be allocated exactly once in total. -/
theorem fractional_cover (s : Finset ι) (g : Finset κ) (d : ι → ℝ)
    (w : κ → ι → ℝ) (hw : ∀ j ∈ g, ∀ i ∈ s, 0 ≤ w j i)
    (one : ∀ i ∈ s, (∑ j ∈ g, w j i) = 1) :
    cost s d =
      (∑ j ∈ g, cost s (fun i => w j i * d i)) +
        cost g (fun j => ∑ i ∈ s, w j i * d i) := by
  have total (f : ι → ℝ) :
      (∑ j ∈ g, ∑ i ∈ s, w j i * f i) = ∑ i ∈ s, f i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_mul, one i hi, one_mul]
  have variation : (∑ j ∈ g, ∑ i ∈ s, |w j i * d i|) = ∑ i ∈ s, |d i| := by
    refine Eq.trans ?_ (total (fun i => |d i|))
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [abs_mul, abs_of_nonneg (hw j hj i hi)]
  simp only [cost, ← sum_div, sum_sub_distrib, variation, total d]
  ring

variable [DecidableEq ι]

noncomputable def correction (A B : Finset ι) (d : ι → ℝ) : ℝ :=
  (|∑ i ∈ A, d i| + |∑ i ∈ B, d i| - |∑ i ∈ A ∩ B, d i| - |∑ i ∈ A ∪ B, d i|) / 2

theorem union_cost (A B : Finset ι) (d : ι → ℝ) :
    cost (A ∪ B) d =
      cost A d + cost B d - cost (A ∩ B) d + correction A B d := by
  unfold cost correction
  have h : (∑ i ∈ A ∪ B, |d i|) + (∑ i ∈ A ∩ B, |d i|) =
      (∑ i ∈ A, |d i|) + (∑ i ∈ B, |d i|) := sum_union_inter
  linarith only [h]

theorem correction_disjoint (A B : Finset ι) (d : ι → ℝ) (h : Disjoint A B) :
    correction A B d = fee (∑ i ∈ A, d i) (∑ i ∈ B, d i) := by
  simp [correction, fee, disjoint_iff_inter_eq_empty.mp h, sum_union h]

/-- The atoms have values (2, 1, -2) and the middle atom is shared. -/
theorem correction_positive :
    correction ({0,1} : Finset ℕ) {1,2}
      (fun i => if i = 0 then 2 else if i = 1 then 1 else -2) = 1 := by
  rw [correction, show ({0,1} : Finset ℕ) ∩ {1,2} = {1} by decide,
      show ({0,1} : Finset ℕ) ∪ {1,2} = {0,1,2} by decide]
  norm_num

/-- The same cover with values (-1, 1, -1). Both local nets vanish. -/
theorem correction_negative :
    correction ({0,1} : Finset ℕ) {1,2} (fun i => if i = 1 then 1 else -1) = -1 := by
  rw [correction, show ({0,1} : Finset ℕ) ∩ {1,2} = {1} by decide,
      show ({0,1} : Finset ℕ) ∪ {1,2} = {0,1,2} by decide]
  norm_num

#print axioms fractional_cover
#print axioms union_cost
#print axioms correction_disjoint
#print axioms correction_positive
#print axioms correction_negative
end GreenOverlap
