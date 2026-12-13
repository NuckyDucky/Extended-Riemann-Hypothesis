import CylinderCases
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Short tests from the rank of an integral matrix

Choose actual columns of the original matrix. The rational change of
basis is used only to propagate zero, so its denominators never enter
the bound on the signed test.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r : ℕ} {I J : Type} [Fintype I] [Fintype J]

def rational (M : I → J → ℤ) : Matrix I J ℚ := Matrix.of fun i j => (M i j : ℚ)

def dim (M : I → J → ℤ) := (rational M).rank

theorem select_basis (M : I → J → ℤ) :
    ∃ p : Fin (dim M) → J, LinearIndependent ℚ ((rational M).col ∘ p) ∧ ∀ f : I → ℤ,
      (∀ k, ∑ i, f i * M i (p k) = 0) → ∀ j, ∑ i, f i * M i j = 0 := by
  obtain ⟨K,a,inj,sp,li⟩ := exists_linearIndependent' ℚ (rational M).col
  let _ : Fintype K := Fintype.ofInjective a inj
  have card : Fintype.card K = dim M := by
    rw [← finrank_span_eq_card li,sp,dim,Matrix.rank_eq_finrank_span_cols]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun k => a (e.symm k),li.comp e.symm e.symm.injective,?_⟩
  intro f hf j
  have hz (k : K) : ∑ i, f i * M i (a k) = 0 := by simpa using hf (e k)
  have h : (rational M).col j ∈ Submodule.span ℚ (Set.range ((rational M).col ∘ a)) := by
    rw [sp]
    exact Submodule.subset_span (Set.mem_range_self j)
  have ann : ∑ i, (f i : ℚ) * (rational M).col j i = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => ∑ i, (f i : ℚ) * x i = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨k,rfl⟩
      change ∑ i, (f i : ℚ) * (M i (a k) : ℚ) = 0
      exact_mod_cast hz k
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy,zero_add]
    · intro c x _ hx
      simp only [Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(f _) : ℚ) c]
      rw [← mul_sum,hx,mul_zero]
  change ∑ i, (f i : ℚ) * (M i j : ℚ) = 0 at ann
  exact_mod_cast ann

theorem select (M : I → J → ℤ) :
    ∃ p : Fin (dim M) → J, ∀ f : I → ℤ,
      (∀ k, ∑ i, f i * M i (p k) = 0) → ∀ j, ∑ i, f i * M i j = 0 := by
  obtain ⟨p,_,h⟩ := select_basis M
  exact ⟨p,h⟩

theorem null [Nonempty I] (hw : 0 < w) (hi : Fintype.card I ≤ 2^(2*w))
    (M : I → J → ℤ) (bound : ∀ i j, |M i j| ≤ 2^w)
    (low : 2 * dim M ≤ Fintype.card I) :
    ∃ f : I → ℤ, (∀ i, |f i| ≤ 2^(6*w)) ∧
      (∀ j, ∑ i, f i * M i j = 0) ∧ ∃ i, f i ≠ 0 := by
  obtain ⟨p,kill⟩ := select M
  obtain ⟨f,size,hz,ne⟩ := kernel hw hi (fun k i => M i (p k))
    (fun k i => bound _ _) (by simpa using low)
  exact ⟨f,size,kill f hz,ne⟩

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.select_basis
#print axioms FieldTarget.CylinderTest.select
#print axioms FieldTarget.CylinderTest.null
