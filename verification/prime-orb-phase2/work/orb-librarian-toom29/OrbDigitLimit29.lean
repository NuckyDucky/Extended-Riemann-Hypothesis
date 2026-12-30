import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

namespace PrimeOrb.DigitLimit29
open Polynomial

/-- At d=2, s=3, a two-bit improvement of the centered height 16
would require height 4. Every integral affine lift of 7 exceeds it. -/
theorem lower (P : ℤ[X]) (hd : P.natDegree ≤ 1) (he : P.eval 4 = 7) :
    5 ≤ max |P.eval (-2)| |P.eval 2| := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  simp only [eval_add,eval_mul,eval_C,eval_X] at he ⊢
  by_cases ha : a ≤ 1
  · exact le_trans (show 5 ≤ a*2+b by omega)
      ((le_abs_self _).trans (le_max_right _ _))
  · exact le_trans (show 5 ≤ -(a*(-2)+b) by omega)
      ((neg_le_abs _).trans (le_max_left _ _))

theorem attain :
    ∃ P : ℤ[X], P.natDegree ≤ 1 ∧ P.eval 4 = 7 ∧
      max |P.eval (-2)| |P.eval 2| = 5 ∧
      ∀ z : ℤ, |z| ≤ 2 → |P.eval z| ≤ 5 := by
  refine ⟨X + C 3, (natDegree_X_add_C _).le, ?_, ?_, ?_⟩
  · norm_num [eval_add,eval_C,eval_X]
  · norm_num [eval_add,eval_C,eval_X,max_def]
  · intro z hz
    rw [eval_add,eval_X,eval_C,abs_le]
    rw [abs_le] at hz
    omega

#print axioms lower
#print axioms attain
end PrimeOrb.DigitLimit29
