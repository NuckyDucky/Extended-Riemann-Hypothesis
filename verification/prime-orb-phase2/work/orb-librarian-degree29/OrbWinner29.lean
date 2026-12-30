import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Independent winning-row proof. The original support degrees never change. -/
noncomputable section
namespace PrimeOrb.Winner29
open Finset
open scoped Classical
variable {𝕜 I J : Type*} [Field 𝕜] [Fintype I] [Fintype J]
variable (M : Matrix I J 𝕜)

def r (i : I) := (univ.filter fun j => M i j ≠ 0).card
def c (j : J) := (univ.filter fun i => M i j ≠ 0).card
def key (i : I) := r M i * Fintype.card I + ((Fintype.equivFin I) i).val

theorem degree_le {i a : I} (h : key M i ≤ key M a) : r M i ≤ r M a := by
  by_contra! hn
  have hlt : key M a < (r M a + 1) * Fintype.card I := by
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_left ((Fintype.equivFin I) a).isLt _
  exact (not_lt_of_ge h) (hlt.trans_le
    ((Nat.mul_le_mul_right _ hn).trans (Nat.le_add_right _ _)))

theorem key_injective : Function.Injective (key M) := by
  intro i a h
  have e := le_antisymm (degree_le M h.le) (degree_le M h.ge)
  unfold key at h
  rw [e] at h
  exact (Fintype.equivFin I).injective (Fin.ext (Nat.add_left_cancel h))

def won (i : I) := univ.filter fun j =>
  M i j ≠ 0 ∧ ∀ a, M a j ≠ 0 → key M i ≤ key M a

def winners := univ.filter fun i => (won M i).Nonempty

theorem wins {i : I} {j : J} (h : j ∈ won M i) :
    M i j ≠ 0 ∧ ∀ a, M a j ≠ 0 → key M i ≤ key M a :=
  (mem_filter.mp h).2

theorem unique {i a : I} {j : J} (hi : j ∈ won M i) (ha : j ∈ won M a) : i = a :=
  key_injective M (le_antisymm ((wins M hi).2 a (wins M ha).1)
    ((wins M ha).2 i (wins M hi).1))

theorem exists_winner {j : J} (h : ∃ i, M i j ≠ 0) :
    ∃ i ∈ winners M, j ∈ won M i := by
  obtain ⟨a,ha⟩ := h
  let T := univ.filter fun i => M i j ≠ 0
  have ne : T.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨i,hi,lo⟩ := T.exists_min_image (key M) ne
  have win : j ∈ won M i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,
    fun u hu => lo u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,j,win⟩,win⟩

theorem independent : LinearIndependent 𝕜
    (M.submatrix (fun i : ↥(winners M) => i.val) id).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let T := univ.filter fun a => g a ≠ 0
  have ne : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,top⟩ := T.exists_max_image (fun u => key M u.val) ne
  obtain ⟨j,hj⟩ := (mem_filter.mp a.property).2
  have hj' := wins M hj
  have eval := congrFun hg j
  rw [Finset.sum_apply, sum_eq_single_of_mem a (mem_univ _)] at eval
  · exact (mul_ne_zero (mem_filter.mp ha).2 hj'.1) eval
  · intro b _ diff
    change g b * M b.val j = 0
    by_cases hb : g b = 0
    · rw [hb,zero_mul]
    have le := top b (mem_filter.mpr ⟨mem_univ _,hb⟩)
    have z : M b.val j = 0 := by
      by_contra nz
      exact diff (Subtype.ext (key_injective M (le_antisymm le (hj'.2 _ nz))))
    rw [z,mul_zero]

theorem winners_le_rank : (winners M).card ≤ M.rank := by
  have h := M.rank_submatrix_le (fun i : ↥(winners M) => i.val) id
  rw [(independent M).rank_matrix, Fintype.card_coe] at h
  exact h

def charge (j : J) : ℚ :=
  ∑ i, if M i j ≠ 0 then 1 / ((r M i : ℚ) * (c M j : ℚ)) else 0

def columnLoss (i : I) (j : J) : ℚ := 1 / (r M i : ℚ) - charge M j

theorem columnLoss_eq {i : I} {j : J} (h : j ∈ won M i) :
    columnLoss M i j = ∑ a ∈ univ.filter (fun a => M a j ≠ 0),
      (1 / ((r M i : ℚ) * (c M j : ℚ)) - 1 / ((r M a : ℚ) * (c M j : ℚ))) := by
  have hr : 0 < r M i := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(wins M h).1⟩⟩
  have hc : 0 < c M j := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(wins M h).1⟩⟩
  unfold columnLoss charge
  rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change 1 / (r M i : ℚ) - _ =
    (c M j : ℚ) * (1 / ((r M i : ℚ) * (c M j : ℚ))) - _
  congr 1
  field_simp

theorem columnLoss_nonneg {i : I} {j : J} (h : j ∈ won M i) : 0 ≤ columnLoss M i j := by
  have hr : 0 < r M i := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(wins M h).1⟩⟩
  have hc : 0 < c M j := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(wins M h).1⟩⟩
  rw [columnLoss_eq M h]
  apply sum_nonneg
  intro a ha
  have e : (r M i : ℚ) ≤ (r M a : ℚ) := by
    exact_mod_cast degree_le M ((wins M h).2 a (mem_filter.mp ha).2)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right e (by positivity)))

theorem regroup :
    (∑ j, charge M j) = ∑ i ∈ winners M, ∑ j ∈ won M i, charge M j := by
  unfold won
  simp_rw [sum_filter]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : ∃ i, M i j ≠ 0
  · obtain ⟨i,hi,hj⟩ := exists_winner M h
    rw [sum_eq_single_of_mem i hi]
    · exact if_pos (wins M hj)
    · intro a _ hn
      exact if_neg (fun ha => hn (unique M (mem_filter.mpr ⟨mem_univ _,ha⟩) hj))
  · have z : charge M j = 0 := by
      unfold charge
      exact sum_eq_zero fun i _ => if_neg (fun hi => h ⟨i,hi⟩)
    rw [z]
    simp

def rowLoss (i : I) : ℚ := 1 - (won M i).card * (1 / (r M i : ℚ))

theorem rowLoss_nonneg {i : I} (hi : i ∈ winners M) : 0 ≤ rowLoss M i := by
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  have hr : 0 < r M i := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(wins M hj).1⟩⟩
  have size : (won M i).card ≤ r M i :=
    card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(wins M h).1⟩)
  unfold rowLoss
  rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast size

theorem row_identity (i : I) :
    rowLoss M i + (∑ j ∈ won M i, columnLoss M i j) =
      1 - ∑ j ∈ won M i, charge M j := by
  unfold rowLoss columnLoss
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  abel

theorem deficit :
    (M.rank : ℚ) - (∑ j, charge M j) =
      ((M.rank : ℚ) - (winners M).card) +
        ∑ i ∈ winners M, (rowLoss M i + ∑ j ∈ won M i, columnLoss M i j) := by
  simp_rw [row_identity]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,regroup]
  abel

theorem degree_bound :
    (∑ i, ∑ j, if M i j ≠ 0 then 1 / ((r M i : ℚ) * (c M j : ℚ)) else 0) ≤
      (M.rank : ℚ) := by
  rw [sum_comm]
  change (∑ j, charge M j) ≤ _
  rw [← sub_nonneg,deficit]
  exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast winners_le_rank M))
    (sum_nonneg fun i hi => add_nonneg (rowLoss_nonneg M hi)
      (sum_nonneg fun j hj => columnLoss_nonneg M hj))

#print axioms independent
#print axioms winners_le_rank
#print axioms columnLoss_eq
#print axioms regroup
#print axioms rowLoss_nonneg
#print axioms deficit
#print axioms degree_bound
end PrimeOrb.Winner29
end

