import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A real finite test supported on a selected conjugacy class.
The polynomial degree bound is fixed before the phase is chosen. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Polynomial
open scoped ComplexConjugate

def read (N : ℕ) (v : ℕ → ℝ) (z : ℂ) := ∑ i ∈ range N, (v i : ℂ) * z^i

theorem read_conj (N : ℕ) (v : ℕ → ℝ) (z : ℂ) :
    read N v (conj z) = conj (read N v z) := by
  simp [read,map_sum]

theorem real_coeff (P : ℂ[X]) (c z : ℂ) :
    read (P.natDegree + 1) (fun n => 2*(c * P.coeff n).re) z =
      c * P.eval z + conj (c * P.eval (conj z)) := by
  rw [read,eval_eq_sum_range,eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum,
    map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr (w : ℂ) : ((2*w.re : ℝ) : ℂ) = w + conj w := by
    apply Complex.ext <;> simp <;> ring
  rw [hr]
  simp only [map_mul,map_pow,starRingEnd_self_apply]
  ring

theorem select_pair (S : Finset ℂ) (z : ℂ) :
    ∃ N : ℕ, ∀ c : ℂ, ∃ v : ℕ → ℝ, ∀ y ∈ S,
      read N v y = (if y = z then c else 0) + (if conj y = z then conj c else 0) := by
  classical
  let T := insert z (S ∪ S.image conj)
  let p : ℂ[X] := Lagrange.basis T id z
  have h (y : ℂ) (hy : y ∈ T) : p.eval y = if y = z then 1 else 0 := by
    split
    next e =>
      subst y
      exact Lagrange.eval_basis_self (s:=T) (v:=id) (Set.injOn_id _) hy
    next e => exact Lagrange.eval_basis_of_ne (s:=T) (v:=id) (Ne.symm e) hy
  refine ⟨p.natDegree+1,fun c => ⟨fun i => 2 * (c * p.coeff i).re,fun y hy => ?_⟩⟩
  have h1 : y ∈ T := mem_insert_of_mem (mem_union_left _ hy)
  have h2 : conj y ∈ T := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hy))
  rw [real_coeff,h y h1,h (conj y) h2]
  split_ifs <;> simp

theorem probe_zero {w : ℂ} (h : ∀ c : ℂ, 0 ≤ (w * c^2).re) : w = 0 := by
  have h1 := h 1
  have h2 := h Complex.I
  have h3 := h (1+Complex.I)
  have h4 := h (1-Complex.I)
  simp [pow_two,Complex.mul_re,Complex.mul_im] at h1 h2 h3 h4
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.select_pair
#print axioms FieldTarget.NewtonReview.SquareTest.probe_zero
