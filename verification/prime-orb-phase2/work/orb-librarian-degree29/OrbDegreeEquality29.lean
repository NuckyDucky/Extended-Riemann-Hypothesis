import OrbWinner29
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace PrimeOrb.Winner29
open Finset
open scoped Classical
variable {𝕜 I J : Type*} [Field 𝕜] [Fintype I] [Fintype J]
variable (M : Matrix I J 𝕜)

def Tight : Prop := (∑ j, charge M j) = (M.rank : ℚ)
def Cross : Prop := ∀ i a j, M i j ≠ 0 → M a j ≠ 0 →
  ∀ l, M i l * M a j = M a l * M i j

def supp (i : I) := univ.filter fun j => M i j ≠ 0
theorem mem_supp {i : I} {j : J} : j ∈ supp M i ↔ M i j ≠ 0 := by
  simp [supp]

theorem tight_losses (h : Tight M) :
    M.rank = (winners M).card ∧ ∀ i ∈ winners M,
      won M i = supp M i ∧ ∀ j ∈ won M i, columnLoss M i j = 0 := by
  have e := deficit M
  unfold Tight at h
  rw [h, sub_self] at e
  have hn : ∀ i ∈ winners M, 0 ≤ rowLoss M i + ∑ j ∈ won M i, columnLoss M i j :=
    fun i hi => add_nonneg (rowLoss_nonneg M hi)
      (sum_nonneg fun _ hj => columnLoss_nonneg M hj)
  have hr : ((winners M).card : ℚ) ≤ M.rank := by exact_mod_cast winners_le_rank M
  have hs := sum_nonneg hn
  constructor
  · have er : (M.rank : ℚ) = (winners M).card := by linarith
    exact_mod_cast er
  intro i hi
  have ez := (sum_eq_zero_iff_of_nonneg hn).mp (by linarith) i hi
  have hrow := rowLoss_nonneg M hi
  have hc : ∀ j ∈ won M i, 0 ≤ columnLoss M i j := fun _ hj => columnLoss_nonneg M hj
  have hsum := sum_nonneg hc
  refine ⟨?_, (sum_eq_zero_iff_of_nonneg hc).mp (by linarith)⟩
  have zero : rowLoss M i = 0 := by linarith
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  have hp : 0 < r M i := card_pos.mpr ⟨j,(mem_supp M).mpr (wins M hj).1⟩
  unfold rowLoss at zero
  rw [sub_eq_zero, ← mul_div_assoc, mul_one, eq_div_iff (by positivity), one_mul] at zero
  apply eq_of_subset_of_card_le (fun _ hx => (mem_supp M).mpr (wins M hx).1)
  change r M i ≤ (won M i).card
  exact_mod_cast zero.le

theorem same_degree {i a : I} {j : J} (hj : j ∈ won M i)
    (hz : columnLoss M i j = 0) (ha : M a j ≠ 0) : r M i = r M a := by
  have hr : 0 < r M i := card_pos.mpr ⟨j,(mem_supp M).mpr (wins M hj).1⟩
  have hc : 0 < c M j := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(wins M hj).1⟩⟩
  rw [columnLoss_eq M hj] at hz
  have eq : 1 / ((r M i : ℚ) * (c M j : ℚ)) - 1 / ((r M a : ℚ) * (c M j : ℚ)) = 0 := by
    apply (sum_eq_zero_iff_of_nonneg ?_).mp hz a (mem_filter.mpr ⟨mem_univ _,ha⟩)
    intro u hu
    have le : (r M i : ℚ) ≤ r M u := by
      exact_mod_cast degree_le M ((wins M hj).2 u (mem_filter.mp hu).2)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right le (by positivity)))
  rw [sub_eq_zero,one_div,one_div,inv_inj] at eq
  have e := mul_right_cancel₀ (show (c M j : ℚ) ≠ 0 by positivity) eq
  exact_mod_cast e

abbrev WMat := M.submatrix (fun i : ↥(winners M) => i.val) id

theorem spans (h : M.rank = (winners M).card) :
    Submodule.span 𝕜 (Set.range (WMat M).row) = Submodule.span 𝕜 (Set.range M.row) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  rw [Matrix.finrank_span_range_row, Matrix.finrank_span_range_row,
    (independent M).rank_matrix, Fintype.card_coe, h]

theorem representative (h : Tight M) {i a : I} {j : J} (hj : j ∈ won M i)
    (ha : M a j ≠ 0) : ∀ l, M a l * M i j = M i l * M a j := by
  obtain ⟨hr,hw⟩ := tight_losses M h
  have hi : i ∈ winners M := mem_filter.mpr ⟨mem_univ _,j,hj⟩
  have hij := (wins M hj).1
  have localEq : ∀ l ∈ supp M i, M a l * M i j = M i l * M a j := by
    intro l hl
    let S : Submodule 𝕜 (J → 𝕜) :=
      { carrier := {v | v l * M i j = M i l * v j}
        zero_mem' := by simp
        add_mem' := by
          intro u v hu hv
          change u l * M i j = M i l * u j at hu
          change v l * M i j = M i l * v j at hv
          change (u l + v l) * M i j = M i l * (u j + v j)
          rw [add_mul,mul_add,hu,hv]
        smul_mem' := by
          intro b v hv
          change v l * M i j = M i l * v j at hv
          change b * v l * M i j = M i l * (b * v j)
          rw [mul_assoc,hv,mul_left_comm] }
    have sub : Submodule.span 𝕜 (Set.range M.row) ≤ S := by
      rw [← spans M hr]
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      change M u.val l * M i j = M i l * M u.val j
      by_cases eu : u.val = i
      · rw [eu]
      have z : ∀ k ∈ won M i, M u.val k = 0 := by
        intro k hk
        by_contra nz
        exact eu (unique M (by rw [(hw u.val u.property).1]; exact (mem_supp M).mpr nz) hk)
      rw [z l (by rw [(hw i hi).1]; exact hl), z j hj, zero_mul, mul_zero]
    have ma : M.row a ∈ Submodule.span 𝕜 (Set.range M.row) := Submodule.subset_span ⟨a,rfl⟩
    exact sub ma
  have eq : supp M i = supp M a := by
    apply eq_of_subset_of_card_le
    · intro l hl
      apply (mem_supp M).mpr
      intro z
      exact (mul_ne_zero ((mem_supp M).mp hl) ha) ((localEq l hl).symm.trans (by rw [z,zero_mul]))
    exact (same_degree M hj ((hw i hi).2 j hj) ha).ge
  intro l
  by_cases hl : l ∈ supp M i
  · exact localEq l hl
  have hl' : l ∉ supp M a := eq ▸ hl
  rw [mem_supp,not_not] at hl hl'
  simp only [hl, hl', zero_mul]

theorem cross_of_tight (h : Tight M) : Cross M := by
  intro i a j hi ha l
  obtain ⟨u,_,hj⟩ := exists_winner M ⟨i,hi⟩
  apply mul_right_cancel₀ (wins M hj).1
  calc
    _ = (M i l * M u j) * M a j := by ring
    _ = (M a l * M u j) * M i j := by
      rw [representative M h hj hi l, representative M h hj ha l]
      ring
    _ = _ := by ring

theorem same_support (h : Cross M) {i a : I} {j : J} (hi : M i j ≠ 0)
    (ha : M a j ≠ 0) : supp M i = supp M a := by
  ext l
  rw [mem_supp,mem_supp]
  constructor
  · intro nz z
    exact mul_ne_zero nz ha ((h i a j hi ha l).trans (by rw [z,zero_mul]))
  · intro nz z
    exact mul_ne_zero nz hi ((h a i j ha hi l).trans (by rw [z,zero_mul]))

theorem full_wins (h : Cross M) {i : I} (hi : i ∈ winners M) : won M i = supp M i := by
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  apply Subset.antisymm
  · exact fun _ hl => (mem_supp M).mpr (wins M hl).1
  intro l hl
  have hil := (mem_supp M).mp hl
  refine mem_filter.mpr ⟨mem_univ _,hil,?_⟩
  intro a ha
  apply (wins M hj).2 a
  apply (mem_supp M).mp
  rw [← same_support M h hil ha]
  exact (mem_supp M).mpr (wins M hj).1

theorem rank_of_cross (h : Cross M) : M.rank = (winners M).card := by
  apply le_antisymm _ (winners_le_rank M)
  have sub : Submodule.span 𝕜 (Set.range M.row) ≤
      Submodule.span 𝕜 (Set.range (WMat M).row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases ex : ∃ j, M a j ≠ 0
    · obtain ⟨j,ha⟩ := ex
      obtain ⟨i,hi,hj⟩ := exists_winner M ⟨a,ha⟩
      have nz := (wins M hj).1
      have he : M.row a = (M a j / M i j) • M.row i := by
        funext l
        change M a l = (M a j / M i j) * M i l
        rw [div_mul_eq_mul_div, eq_div_iff nz, h a i j ha nz l, mul_comm]
      rw [he]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨i,hi⟩,rfl⟩
    · have he : M.row a = 0 := by
        funext l
        by_contra hn
        exact ex ⟨l,hn⟩
      rw [he]
      exact Submodule.zero_mem _
  have le := Submodule.finrank_mono sub
  rw [Matrix.finrank_span_range_row, Matrix.finrank_span_range_row,
    (independent M).rank_matrix, Fintype.card_coe] at le
  exact le

theorem tight_of_cross (h : Cross M) : Tight M := by
  unfold Tight
  apply Eq.symm
  rw [← sub_eq_zero, deficit, rank_of_cross M h, sub_self, zero_add]
  apply sum_eq_zero
  intro i hi
  have hz : rowLoss M i = 0 := by
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    have hr : 0 < r M i := card_pos.mpr ⟨j,(mem_supp M).mpr (wins M hj).1⟩
    unfold rowLoss
    rw [full_wins M h hi]
    change 1 - (r M i : ℚ) * (1 / (r M i : ℚ)) = 0
    rw [← mul_div_assoc,mul_one,div_self (by positivity),sub_self]
  rw [hz, zero_add]
  apply sum_eq_zero
  intro j hj
  rw [columnLoss_eq M hj]
  apply sum_eq_zero
  intro a ha
  have e : r M i = r M a := congrArg Finset.card
    (same_support M h (wins M hj).1 (mem_filter.mp ha).2)
  rw [e,sub_self]

theorem equality_iff :
    (∑ i, ∑ j, if M i j ≠ 0 then 1 / ((r M i : ℚ) * (c M j : ℚ)) else 0) =
      (M.rank : ℚ) ↔ Cross M := by
  rw [sum_comm]
  exact ⟨cross_of_tight M, tight_of_cross M⟩

#print axioms tight_losses
#print axioms same_degree
#print axioms representative
#print axioms cross_of_tight
#print axioms same_support
#print axioms rank_of_cross
#print axioms tight_of_cross
#print axioms equality_iff
end PrimeOrb.Winner29
end

