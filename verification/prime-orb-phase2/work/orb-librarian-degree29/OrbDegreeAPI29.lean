import OrbDegree29
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic

/-! Support adapters. Selected entries keep the degrees of the full matrix. -/
noncomputable section
namespace PrimeOrb.Degree29
open Finset
open scoped Classical
variable {𝕜 I J X : Type*} [Field 𝕜] [Fintype I] [Fintype J]
variable (M : Matrix I J 𝕜)

def entries : Finset (I × J) := univ.filter fun z => M z.1 z.2 ≠ 0

theorem support_bound :
    ∑ z ∈ entries M, 1 / ((r M z.1 : ℚ) * (c M z.2 : ℚ)) ≤ (M.rank : ℚ) := by
  unfold entries
  rw [sum_filter, Fintype.sum_prod_type]
  exact degree_bound M

theorem transpose_bound :
    ∑ z ∈ entries M.transpose, 1 / ((c M z.1 : ℚ) * (r M z.2 : ℚ)) ≤
      (M.rank : ℚ) := by
  have h := support_bound M.transpose
  rw [Matrix.rank_transpose] at h
  exact h

/-- Injectivity is needed only on the chosen sample. No surjectivity is needed. -/
theorem sample_bound (S : Finset X) (u : X → I) (v : X → J)
    (inj : Set.InjOn (fun x => (u x, v x)) (S : Set X))
    (nz : ∀ x ∈ S, M (u x) (v x) ≠ 0) :
    ∑ x ∈ S, 1 / ((r M (u x) : ℚ) * (c M (v x) : ℚ)) ≤ (M.rank : ℚ) := by
  have sub : S.image (fun x => (u x, v x)) ⊆ entries M := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, nz x hx⟩
  refine le_trans ?_ (support_bound M)
  calc
    _ = ∑ z ∈ S.image (fun x => (u x, v x)),
        1 / ((r M z.1 : ℚ) * (c M z.2 : ℚ)) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

theorem sample_bound_real (S : Finset X) (u : X → I) (v : X → J)
    (inj : Set.InjOn (fun x => (u x, v x)) (S : Set X))
    (nz : ∀ x ∈ S, M (u x) (v x) ≠ 0) :
    ∑ x ∈ S, 1 / ((r M (u x) : ℝ) * (c M (v x) : ℝ)) ≤ (M.rank : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (sample_bound M S u v inj nz)
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast] using h

theorem support_bound_real :
    ∑ z ∈ entries M, 1 / ((r M z.1 : ℝ) * (c M z.2 : ℝ)) ≤ (M.rank : ℝ) := by
  apply sample_bound_real M (entries M) Prod.fst Prod.snd
  · intro x _ y _ h
    exact h
  · intro z hz
    exact (mem_filter.mp hz).2

theorem degree_bound_real :
    (∑ i, ∑ j, if M i j ≠ 0 then 1 / ((r M i : ℝ) * (c M j : ℝ)) else 0) ≤
      (M.rank : ℝ) := by
  have h := support_bound_real M
  rw [entries, sum_filter, Fintype.sum_prod_type] at h
  exact h

#print axioms support_bound
#print axioms transpose_bound
#print axioms sample_bound
#print axioms sample_bound_real
#print axioms support_bound_real
#print axioms degree_bound_real
end PrimeOrb.Degree29
end
