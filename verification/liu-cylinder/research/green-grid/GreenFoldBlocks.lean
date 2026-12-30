import GreenJoin

/-! A weighted square-root estimate at any resolution. No division by cell
widths, so empty blocks and blocks of zero weight are permitted. -/
namespace GreenFoldBlocks
open Finset
noncomputable section
variable {ι κ τ : Type*}

def L (s : Finset ι) (h X : ι → ℝ) := ∑ i ∈ s, h i * |X i|

def H (s : Finset ι) (h X : ι → ℝ) :=
  Real.sqrt ((∑ i ∈ s, h i) * ∑ i ∈ s, h i * (X i)^2)

theorem single (s : Finset ι) (h X : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) :
    L s h X ≤ H s h X := by
  unfold L H
  apply Real.le_sqrt_of_sq_le
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s hh
  · exact fun i hi => mul_nonneg (hh i hi) (sq_nonneg _)
  · intro i _
    rw [mul_pow, sq_abs]
    exact le_of_eq (by ring)

variable [DecidableEq ι] (s : Finset ι) (h X : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i)
  (g : Finset κ) (block : κ → Finset ι)
  (disj : (g : Set κ).PairwiseDisjoint block) (cover : g.biUnion block = s)

include hh disj cover

theorem partition :
    L s h X ≤ ∑ j ∈ g, H (block j) h X ∧
    (∑ j ∈ g, H (block j) h X) ≤ H s h X := by
  subst s
  have pos (j) (hj : j ∈ g) : ∀ i ∈ block j, 0 ≤ h i :=
    fun i hi => hh i (mem_biUnion.mpr ⟨j,hj,hi⟩)
  constructor
  · rw [L, sum_biUnion disj]
    exact sum_le_sum fun j hj => single (block j) h X (pos j hj)
  · unfold H
    apply Real.le_sqrt_of_sq_le
    rw [sum_biUnion disj, sum_biUnion disj]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun j hj => sum_nonneg (pos j hj)
    · exact fun j hj => sum_nonneg fun i hi => mul_nonneg (pos j hj i hi) (sq_nonneg _)
    · intro j hj
      exact (Real.sq_sqrt (mul_nonneg (sum_nonneg (pos j hj))
        (sum_nonneg fun i hi => mul_nonneg (pos j hj i hi) (sq_nonneg _)))).le

theorem cost_bounds :
    let D := ∑ i ∈ s, h i * X i
    let B := ((∑ j ∈ g, H (block j) h X) - |D|)/2
    GreenJoin.cost s (fun i => h i * X i) ≤ B ∧ B ≤ (H s h X - |D|)/2 := by
  have mass : (∑ i ∈ s, |h i * X i|) = L s h X := by
    apply sum_congr rfl
    intro i hi
    rw [abs_mul, abs_of_nonneg (hh i hi)]
  obtain ⟨low,high⟩ := partition s h X hh g block disj cover
  simp only [GreenJoin.cost, mass]
  constructor <;> linarith

/- Each coarse block may be split independently. -/
omit disj in
theorem refinement (f : κ → Finset τ) (sub : κ → τ → Finset ι)
    (hd : ∀ j ∈ g, ((f j : Finset τ) : Set τ).PairwiseDisjoint (sub j))
    (hc : ∀ j ∈ g, (f j).biUnion (sub j) = block j) :
    (∑ j ∈ g, ∑ k ∈ f j, H (sub j k) h X) ≤ ∑ j ∈ g, H (block j) h X := by
  apply sum_le_sum
  intro j hj
  have pos : ∀ i ∈ block j, 0 ≤ h i := by
    intro i hi
    apply hh
    rw [← cover]
    exact mem_biUnion.mpr ⟨j,hj,hi⟩
  exact (partition (block j) h X pos (f j) (sub j) (hd j hj) (hc j hj)).2

#print axioms single
#print axioms partition
#print axioms cost_bounds
#print axioms refinement
end
end GreenFoldBlocks
