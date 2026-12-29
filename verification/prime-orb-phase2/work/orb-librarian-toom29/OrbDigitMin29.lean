import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Worst residue for integral affine lifts on the centered nodes.
The radix is 2H and the inclusive input ceiling is Q*(2H). -/
namespace PrimeOrb.DigitMin29
open Polynomial

theorem slope {H Q a b : ℤ} (hH : 2 ≤ H)
    (he : a*(2*H)+b = Q*(2*H)-H+1) :
    2*Q+H-1 ≤ max |a*(-2)+b| |a*2+b| := by
  by_cases ha : a < Q
  · have h := mul_nonneg (show 0 ≤ Q-1-a by omega) (show 0 ≤ 2*H-2 by omega)
    have l : 2*Q+H-1 ≤ a*2+b := by linarith only [he,h]
    exact l.trans ((le_abs_self _).trans (le_max_right _ _))
  · have h := mul_nonneg (show 0 ≤ a-Q by omega) (show 0 ≤ 2*H+2 by omega)
    have l : 2*Q+H-1 ≤ -(a*(-2)+b) := by linarith only [he,h]
    exact l.trans ((neg_le_abs _).trans (le_max_left _ _))

theorem lower {H Q : ℤ} (hH : 2 ≤ H) (P : ℤ[X]) (hd : P.natDegree ≤ 1)
    (he : P.eval (2*H) = Q*(2*H)-H+1) :
    2*Q+H-1 ≤ max |P.eval (-2)| |P.eval 2| := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  simp only [eval_add,eval_mul,eval_C,eval_X] at he ⊢
  exact slope hH he

theorem witness {H Q : ℤ} (hH : 2 ≤ H) (hQ : 1 ≤ Q) :
    |Q*(2*H)-H+1| ≤ Q*(2*H) := by
  have h := mul_le_mul_of_nonneg_right hQ (show 0 ≤ 2*H by omega)
  rw [abs_le]
  constructor <;> linarith

/-- The slope Q attains the lower bound on this input. -/
theorem attain {H Q : ℤ} (hH : 2 ≤ H) (hQ : 1 ≤ Q) :
    ∃ P : ℤ[X], P.natDegree ≤ 1 ∧ P.eval (2*H) = Q*(2*H)-H+1 ∧
      ∀ z : ℤ, |z| ≤ 2 → |P.eval z| ≤ 2*Q+H-1 := by
  refine ⟨C Q * X + C (1-H), ?_, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by simp)
    · rw [natDegree_C]
      decide
  · rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
    ring
  intro z hz
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < Q by omega), abs_of_nonpos (show 1-H ≤ 0 by omega)]
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ Q by omega)]

/-- For every s ≥ 2, use x = 2^s − 2^(s/2) + 1.
The threshold is 2Q+H−1 with Q = 2^(s−(s/2+1)) and H = 2^(s/2). -/
theorem dyadic (s : ℕ) (hs : 2 ≤ s) :
    ∃ x : ℤ, |x| ≤ (2 : ℤ)^s ∧
      ∀ P : ℤ[X], P.natDegree ≤ 1 → P.eval ((2 : ℤ)^(s/2+1)) = x →
        2*(2 : ℤ)^(s-(s/2+1)) + 2^(s/2)-1 ≤ max |P.eval (-2)| |P.eval 2| := by
  let H := (2 : ℤ)^(s/2)
  let Q := (2 : ℤ)^(s-(s/2+1))
  have hH : 2 ≤ H := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show 1 ≤ s/2 by omega))
  have hQ : 1 ≤ Q := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have hb : (2 : ℤ)^(s/2+1) = 2*H := pow_succ' _ _
  have hx : Q*(2*H) = (2 : ℤ)^s := by
    rw [← hb]
    unfold Q
    rw [← pow_add, Nat.sub_add_cancel (show s/2+1 ≤ s by omega)]
  refine ⟨Q*(2*H)-H+1, (witness hH hQ).trans hx.le, ?_⟩
  intro P hd he
  rw [hb] at he
  exact lower hH P hd he

#print axioms slope
#print axioms lower
#print axioms witness
#print axioms attain
#print axioms dyadic
end PrimeOrb.DigitMin29
