import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace PrimeOrb.Degree29
open Finset
open scoped Classical

variable {𝕜 I J : Type*} [Field 𝕜] [Fintype I] [Fintype J]
variable (M : Matrix I J 𝕜)

def r (i : I) : ℕ := (univ.filter fun j => M i j ≠ 0).card
def c (j : J) : ℕ := (univ.filter fun i => M i j ≠ 0).card

private def charge (j : J) : ℚ :=
  ∑ i, if M i j ≠ 0 then 1 / ((r M i : ℚ) * (c M j : ℚ)) else 0

private theorem charge_le (i : I) (j : J) (hij : M i j ≠ 0)
    (small : ∀ a, M a j ≠ 0 → r M i ≤ r M a) :
    charge M j ≤ 1 / (r M i : ℚ) := by
  have hr : 0 < r M i := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  have hc : 0 < c M j := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  unfold charge
  rw [← sum_filter]
  calc
    _ ≤ ∑ _a ∈ univ.filter (fun a => M a j ≠ 0),
        1 / ((r M i : ℚ) * (c M j : ℚ)) := by
      apply sum_le_sum
      intro a ha
      have e : (r M i : ℚ) ≤ (r M a : ℚ) := by exact_mod_cast small a (mem_filter.mp ha).2
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right e (by positivity))
    _ = (c M j : ℚ) * (1 / ((r M i : ℚ) * (c M j : ℚ))) := by
      rw [sum_const,nsmul_eq_mul]
      <;> rfl
    _ = _ := by field_simp

private def space (U : Finset J) : Submodule 𝕜 (I → 𝕜) :=
  Submodule.span 𝕜 (M.col '' (U : Set J))

private theorem drops {U V : Finset J} (sub : V ⊆ U) (i : I)
    (hz : ∀ j ∈ V, M i j = 0) {j : J} (hj : j ∈ U) (hn : M i j ≠ 0) :
    space M V < space M U := by
  have van : ∀ v ∈ space M V, v i = 0 := by
    intro v hv
    unfold space at hv
    refine Submodule.span_induction (p := fun x _ => x i = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k,hk,rfl⟩
      exact hz k hk
    · rfl
    · intro x y _ _ hx hy
      rw [Pi.add_apply,hx,hy,add_zero]
    · intro a x _ hx
      rw [Pi.smul_apply,hx,smul_zero]
  refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (show (V : Set J) ⊆ U from sub))) ?_
  intro h
  have mem : M.col j ∈ space M U := Submodule.subset_span ⟨j,hj,rfl⟩
  exact hn (van _ (h mem))

private theorem remaining (U : Finset J) :
    ∑ j ∈ U, charge M j ≤ (Module.finrank 𝕜 (space M U) : ℚ) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    let active := univ.filter fun i => ∃ j ∈ U, M i j ≠ 0
    by_cases ne : active.Nonempty
    · obtain ⟨i,hi,small⟩ := active.exists_min_image (r M) ne
      obtain ⟨j,hj,hn⟩ := (mem_filter.mp hi).2
      let E := U.filter fun k => M i k ≠ 0
      let V := U.filter fun k => ¬ M i k ≠ 0
      have sub : V ⊆ U := filter_subset _ _
      have strict : V ⊂ U := ⟨sub,fun h => (mem_filter.mp (h hj)).2 hn⟩
      have hz : ∀ k ∈ V, M i k = 0 := fun k hk => not_not.mp (mem_filter.mp hk).2
      have dim := Submodule.finrank_lt_finrank_of_lt (drops M sub i hz hj hn)
      have step : (Module.finrank 𝕜 (space M V) : ℚ) + 1 ≤
          (Module.finrank 𝕜 (space M U) : ℚ) := by
        exact_mod_cast (Nat.succ_le_of_lt dim)
      have hr : 0 < r M i := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
      have size : E.card ≤ r M i := card_le_card (by
        intro k hk
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩)
      have cost : ∑ k ∈ E, charge M k ≤ 1 := by
        calc
          _ ≤ ∑ _k ∈ E, 1 / (r M i : ℚ) := by
            apply sum_le_sum
            intro k hk
            obtain ⟨ku,nz⟩ := mem_filter.mp hk
            exact charge_le M i k nz (fun a ha =>
              small a (mem_filter.mpr ⟨mem_univ _,k,ku,ha⟩))
          _ = (E.card : ℚ) * (1 / (r M i : ℚ)) := by rw [sum_const,nsmul_eq_mul]
          _ ≤ (r M i : ℚ) * (1 / (r M i : ℚ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
          _ = 1 := by field_simp
      rw [← sum_filter_add_sum_filter_not U (fun k => M i k ≠ 0),add_comm]
      exact (add_le_add (ih V strict) cost).trans step
    · have zero (j : J) (hj : j ∈ U) : charge M j = 0 := by
        unfold charge
        apply sum_eq_zero
        intro i _
        exact ite_eq_right (fun hn => ne ⟨i,mem_filter.mpr ⟨mem_univ _,j,hj,hn⟩⟩)
      rw [sum_eq_zero zero]
      positivity

theorem degree_bound :
    (∑ i, ∑ j, if M i j ≠ 0 then 1 / ((r M i : ℚ) * (c M j : ℚ)) else 0) ≤
      (M.rank : ℚ) := by
  rw [sum_comm]
  have h := remaining M univ
  rw [space, coe_univ, Set.image_univ, Matrix.finrank_span_range_col] at h
  exact h

#print axioms degree_bound
end PrimeOrb.Degree29
end

