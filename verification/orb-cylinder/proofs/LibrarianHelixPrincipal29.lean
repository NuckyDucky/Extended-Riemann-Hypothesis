import LibrarianHelixOverlap29
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace PrimeOrb.HelixSums29
open Finset
variable {d : ℕ}

def value (s t : Mask d) : ℤ :=
  ∏ i, if s i then (if t i then (-1:ℤ) else 2) else 1

theorem vertex_value (p : Bool) (s t : Mask d) :
    column p t (vertex s) = (value s t : ℝ) := by
  unfold column value
  rw [Int.cast_prod]
  apply prod_congr rfl
  intro i _
  unfold vertex
  cases p <;> cases s i <;> cases t i <;> norm_num [row]

theorem mod_two (s t : Mask d) :
    (value s t : ZMod 2) = if changes false s ⊆ changes false t then 1 else 0 := by
  unfold value
  rw [Int.cast_prod]
  by_cases h : changes false s ⊆ changes false t
  · rw [ite_eq_left h]
    apply prod_eq_one
    intro i _
    cases hs : s i
    · simp
    · have ht := h (show i ∈ changes false s by simp [changes,hs])
      have he : t i = true := by simpa [changes] using ht
      rw [he]
      decide
  · rw [ite_eq_right h]
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
    have hs : s i = true := by simpa [changes] using hi
    have ht : t i = false := by simpa [changes] using hj
    apply prod_eq_zero (mem_univ i)
    rw [hs,ht]
    decide

def principal (S : Finset (Mask d)) : Matrix S S ℤ :=
  Matrix.of fun i j => value i.val j.val

theorem principal_unit (S : Finset (Mask d)) :
    IsUnit ((Int.castRingHom (ZMod 2)).mapMatrix (principal S)) := by
  classical
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g he
  by_contra h
  let T := univ.filter (fun i : S => f i ≠ g i)
  have ht : T.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := T.exists_max_image (fun j => size j.val) ht
  let M := (Int.castRingHom (ZMod 2)).mapMatrix (principal S)
  have entry (j : S) : M i j =
      if changes false i.val ⊆ changes false j.val then 1 else 0 := mod_two _ _
  have diag : M i i = 1 := by rw [entry,ite_eq_left (Subset.refl _)]
  have off : ∀ j ∈ univ, j ≠ i → M i j * (f j - g j) = 0 := by
    intro j _ hji
    by_cases heq : f j = g j
    · rw [heq,sub_self,mul_zero]
    have hle : size j.val ≤ size i.val := hmax j (mem_filter.mpr ⟨mem_univ _,heq⟩)
    have hns : ¬ changes false i.val ⊆ changes false j.val := by
      intro hsub
      have hs := eq_of_subset_of_card_le hsub (by rwa [changes_false,changes_false])
      exact hji (Subtype.ext (changes_injective false hs.symm))
    rw [entry,ite_eq_right hns,zero_mul]
  have hsum : (∑ j, M i j * (f j - g j)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun he i)
  rw [sum_eq_single_of_mem i (mem_univ i) off,diag,one_mul] at hsum
  exact (mem_filter.mp hi).2 (sub_eq_zero.mp hsum)

theorem principal_det (S : Finset (Mask d)) :
    ((Int.castRingHom ℝ).mapMatrix (principal S)).det ≠ 0 := by
  have h := ((Matrix.isUnit_iff_isUnit_det _).mp (principal_unit S)).ne_zero
  rw [← RingHom.map_det] at h ⊢
  have hn : (principal S).det ≠ 0 := fun e => h (by rw [e,map_zero])
  change ((principal S).det : ℝ) ≠ 0
  exact_mod_cast hn

theorem principal_zero (S : Finset (Mask d)) (a : Mask d → ℝ)
    (h : ∀ i ∈ S, (∑ j ∈ S, a j * (value i j : ℝ)) = 0) :
    ∀ i ∈ S, a i = 0 := by
  let M := (Int.castRingHom ℝ).mapMatrix (principal S)
  have eq : M.mulVec (fun i => a i.val) = M.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    change (∑ j : S, (value i.val j.val : ℝ) * a j.val) = 0
    rw [← h i.val i.property, ← sum_attach S]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hz := Matrix.mulVec_injective_of_det_ne_zero (principal_det S) eq
  exact fun i hi => congrFun hz ⟨i,hi⟩

#print axioms vertex_value
#print axioms mod_two
#print axioms principal_unit
#print axioms principal_det
#print axioms principal_zero
end PrimeOrb.HelixSums29
end
