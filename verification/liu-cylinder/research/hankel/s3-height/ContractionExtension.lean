import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A symmetric shift with two quadratic bounds extends a Hankel block to a
positive kernel in every degree. The proof uses polarization only.
-/

noncomputable section
namespace FieldTarget.CylinderThesis.Extension
open Finset
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def hankel (a : ℕ → ℝ) (N : ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, p i * p j * a (i+j)

structure Shift (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  A : V →ₗ[ℝ] V
  v : ℕ → V
  next : ∀ i, v (i+1) = A (v i)
  symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫
  plus : ∀ x, 0 ≤ ⟪x, x⟫ + 10 * ⟪x, A x⟫
  minus : ∀ x, 0 ≤ ⟪x, x⟫ - 10 * ⟪x, A x⟫

namespace Shift
variable (S : Shift V)

/-- Testing the two reflected vectors suffices for the contraction estimate. -/
theorem contract (x : V) : ‖S.A x‖ ≤ (1/10 : ℝ) * ‖x‖ := by
  have hp := S.minus (x + (10:ℝ) • S.A x)
  have hm := S.plus (x - (10:ℝ) • S.A x)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hp hm
  have hs : 100 * ‖S.A x‖^2 ≤ ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    linarith only [hp, hm, S.symm x (S.A x)]
  nlinarith only [hs, norm_nonneg x, norm_nonneg (S.A x)]

def moment (i : ℕ) := ⟪S.v i, S.v 0⟫

theorem pair (i j : ℕ) : S.moment (i+j) = ⟪S.v i, S.v j⟫ := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i + j.succ = (i+1)+j by omega, ih, S.next i, S.symm, S.next j]

theorem positive (N : ℕ) (p : ℕ → ℝ) : 0 ≤ hankel S.moment N p := by
  have h := real_inner_self_nonneg (x := ∑ i ∈ range N, p i • S.v i)
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
  simp only [hankel, S.pair, mul_assoc]
  simpa only [real_inner_comm] using h

theorem power (i : ℕ) : ‖S.v i‖ ≤ (1/10 : ℝ)^i * ‖S.v 0‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [S.next, pow_succ']
    exact (S.contract _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num))

theorem decay (k : ℕ) : |S.moment k| ≤ S.moment 0 * (1/10 : ℝ)^k := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (S.power k) (norm_nonneg _)).trans ?_
  rw [moment, real_inner_self_eq_norm_sq]
  exact le_of_eq (by ring)

def Block (a : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ i ≤ d, ∀ j ≤ d, ⟪S.v i, S.v j⟫ = a (i+j) ∧
    ⟪S.v i, S.A (S.v j)⟫ = a (i+j+1)

/-- In dimension d+1 the shifted block determines the extra odd moment. -/
theorem matches_block {a : ℕ → ℝ} {d : ℕ} (h : S.Block a d) (k : ℕ)
    (hk : k < 2*d+2) : S.moment k = a k := by
  by_cases hsmall : k ≤ 2*d
  · let i := min k d
    let j := k-i
    have hi : i ≤ d := min_le_right k d
    have hj : j ≤ d := by unfold j i; omega
    have he : k = i+j := by unfold j i; omega
    exact he.symm ▸ (S.pair i j).trans (h i hi j hj).1
  · have he : k = d + (d+1) := by omega
    rw [he, S.pair, S.next]
    exact (h d le_rfl d le_rfl).2

end Shift
end FieldTarget.CylinderThesis.Extension
end

#print axioms FieldTarget.CylinderThesis.Extension.Shift.contract
#print axioms FieldTarget.CylinderThesis.Extension.Shift.positive
#print axioms FieldTarget.CylinderThesis.Extension.Shift.matches_block
