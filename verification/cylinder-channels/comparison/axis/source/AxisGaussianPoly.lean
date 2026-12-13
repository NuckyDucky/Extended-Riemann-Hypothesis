import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomials for integrals over translated intervals

Integrate each even monomial explicitly at both endpoints. This gives
one polynomial in the translation variable, valid for every translation.
-/

namespace FieldTarget.AxisGaussian
open Polynomial Finset MeasureTheory

theorem integrate (A : ℕ → ℝ) (x B : ℝ) (N : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * N ∧ ∀ u : ℝ,
      p.eval u = ∫ y in x + u - B..x + u, ∑ i ∈ range N, A i * y ^ (2*i) := by
  let P (i : ℕ) : Polynomial ℝ :=
    C (A i / (((2*i : ℕ) : ℝ) + 1)) *
      ((X + C x) ^ (2*i+1) - (X + C (x-B)) ^ (2*i+1))
  refine ⟨∑ i ∈ range N, P i, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := mem_range.mp hi
    unfold P
    refine (natDegree_C_mul_le ..).trans ?_
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_) <;>
      simp only [natDegree_pow, natDegree_X_add_C] <;> omega
  · intro u
    have hi (i : ℕ) (_ : i ∈ range N) :
        IntervalIntegrable (fun y : ℝ => A i * y ^ (2*i)) volume (x + u - B) (x + u) :=
      (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    rw [eval_finsetSum, intervalIntegral.integral_finsetSum hi]
    refine sum_congr rfl fun i _ => ?_
    simp only [P, eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X,
      intervalIntegral.integral_const_mul, integral_pow]
    ring

end FieldTarget.AxisGaussian

#print axioms FieldTarget.AxisGaussian.integrate
