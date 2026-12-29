import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Even input exponents on the five centered nodes. -/
namespace PrimeOrb.DigitPolynomial29
open Polynomial

private theorem affine_lift (B x H b k : ℤ) (he : b + B*k = x)
    (hh : |b| + 2*|k| ≤ H) :
    ∃ P : ℤ[X], P.eval B = x ∧ P.natDegree ≤ 1 ∧
      ∀ z : ℤ, |z| ≤ 2 → |P.eval z| ≤ H := by
  refine ⟨C b + X * C k, ?_, ?_, ?_⟩
  · rw [eval_add, eval_C, eval_mul, eval_X, eval_C, he]
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  intro z hz
  rw [eval_add, eval_C, eval_mul, eval_X, eval_C]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (abs_nonneg k))).trans hh

/-- For radix 4U the final multiple has quotient U and zero remainder.
At every earlier input the quotient is at most U−1. -/
theorem even_radix {U x : ℤ} (hu : 0 < U) (hx : 0 ≤ x) (h : x ≤ U*(4*U)) :
    ∃ P : ℤ[X], P.eval (4*U) = x ∧ P.natDegree ≤ 1 ∧
      ∀ z : ℤ, |z| ≤ 2 → |P.eval z| ≤ 4*U-1 := by
  rcases h.eq_or_lt with e | lt
  · refine affine_lift _ _ _ 0 U ?_ ?_
    · rw [zero_add, mul_comm (4*U) U, e]
    · rw [abs_zero, abs_of_pos hu]
      omega
  let B := 4*U
  let q := x / B
  let r := x % B
  have hp : 0 < B := by unfold B; omega
  have hq : 0 ≤ q := (Int.ediv_nonneg_iff_of_pos hp).mpr hx
  have hqu : q < U := (Int.ediv_lt_iff_lt_mul hp).mpr lt
  have hr : 0 ≤ r := Int.emod_nonneg x hp.ne'
  have hrb : r < 4*U := Int.emod_lt_of_pos x hp
  have eq : r + 4*U*q = x := Int.emod_add_mul_ediv x B
  by_cases small : r ≤ 2*U
  · refine affine_lift _ _ _ r q eq ?_
    rw [abs_of_nonneg hr, abs_of_nonneg hq]
    omega
  refine affine_lift _ _ _ (r-4*U) (q+1) ?_ ?_
  · calc
      _ = r + 4*U*q := by ring
      _ = x := eq
  · rw [abs_of_nonpos (sub_nonpos.mpr hrb.le), abs_of_nonneg (by omega : 0 ≤ q+1)]
    omega

theorem scalar_even (t : ℕ) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^(2*t)) :
    ∃ P : ℤ[X], P.eval ((2 : ℤ)^(t+1)) = x ∧ P.natDegree ≤ 1 ∧
      ∀ z : ℤ, |z| ≤ 2 → |P.eval z| ≤ (2 : ℤ)^(t+1)-1 := by
  cases t with
  | zero =>
    refine affine_lift _ _ _ x 0 (by simp) ?_
    norm_num at hx ⊢
    exact hx
  | succ t =>
    have hb : (2 : ℤ)^(t+1+1) = 4 * (2 : ℤ)^t := by
      rw [pow_succ, pow_succ]
      ring
    have he : (2 : ℤ)^(2*(t+1)) = (2 : ℤ)^t * (4 * (2 : ℤ)^t) := by
      rw [show 2*(t+1) = t+(t+1+1) by omega, pow_add, hb]
    change |x| ≤ (2 : ℤ)^(2*(t+1)) at hx
    rw [he] at hx
    obtain ⟨P,hp,hd,hz⟩ := even_radix (U := (2 : ℤ)^t) (by positivity) (abs_nonneg x) hx
    change ∃ P : ℤ[X], P.eval ((2 : ℤ)^(t+1+1)) = x ∧ P.natDegree ≤ 1 ∧
      ∀ z : ℤ, |z| ≤ 2 → |P.eval z| ≤ (2 : ℤ)^(t+1+1)-1
    rw [hb]
    rcases le_total 0 x with h | h
    · exact ⟨P,hp.trans (abs_of_nonneg h),hd,hz⟩
    · refine ⟨-P, ?_, ?_, ?_⟩
      · rw [eval_neg,hp,abs_of_nonpos h,neg_neg]
      · rw [natDegree_neg]
        exact hd
      · intro z h
        rw [eval_neg,abs_neg]
        exact hz z h

#print axioms even_radix
#print axioms scalar_even
end PrimeOrb.DigitPolynomial29
