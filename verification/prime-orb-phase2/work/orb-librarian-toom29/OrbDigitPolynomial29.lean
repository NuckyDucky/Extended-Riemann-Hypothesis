import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

/-! One integral polynomial per signed scalar, valid simultaneously at all small nodes.
No interpolation, matrix, tensor, or price hypotheses. -/
namespace PrimeOrb.DigitPolynomial29
open Polynomial

/-- With k+1 base-B digits, Horner evaluation costs at most k factors of T. -/
theorem horner_growth (B R T : ℕ) (ht : 1 + R ≤ T) (hB : 0 < B) (k n : ℕ) (hn : n < B^(k+1)) :
    ∃ P : ℤ[X], P.eval (B : ℤ) = (n : ℤ) ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ (R : ℤ) → |P.eval z| ≤ (B : ℤ) * (T : ℤ)^k := by
  induction k generalizing n with
  | zero =>
    rw [zero_add, pow_one] at hn
    refine ⟨C (n : ℤ), eval_C, by simp, ?_⟩
    intro z _
    rw [eval_C, abs_of_nonneg (Int.natCast_nonneg n), pow_zero, mul_one]
    exact_mod_cast hn.le
  | succ k ih =>
    have hq : n / B < B^(k+1) := by
      apply (Nat.div_lt_iff_lt_mul hB).mpr
      rwa [pow_succ B (k+1)] at hn
    obtain ⟨P,he,hd,hp⟩ := ih (n / B) hq
    refine ⟨C ((n % B : ℕ) : ℤ) + X * P, ?_, ?_, ?_⟩
    · rw [eval_add, eval_C, eval_mul, eval_X, he]
      simpa only [Nat.cast_add, Nat.cast_mul] using
        congrArg (fun a : ℕ => (a : ℤ)) (Nat.mod_add_div n B)
    · apply natDegree_add_le_of_degree_le
      · simp
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X, add_comm]
        exact Nat.add_le_add_right hd 1
    intro z hz
    have hrem : ((n % B : ℕ) : ℤ) ≤ (B : ℤ) * (T : ℤ)^k := by
      have pos : 0 < T := by omega
      have le : n % B ≤ B * T^k :=
        (Nat.mod_lt n hB).le.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact_mod_cast le
    have fac : (1 : ℤ) + (R : ℤ) ≤ T := by exact_mod_cast ht
    rw [eval_add, eval_C, eval_mul, eval_X]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Int.natCast_nonneg (n % B)), abs_mul]
    refine (add_le_add hrem (mul_le_mul hz (hp z hz) (abs_nonneg _) (Int.natCast_nonneg R))).trans ?_
    calc
      _ = (1 + (R : ℤ)) * ((B : ℤ) * (T : ℤ)^k) := by rw [add_mul, one_mul]
      _ ≤ (T : ℤ) * ((B : ℤ) * (T : ℤ)^k) := mul_le_mul_of_nonneg_right fac (by positivity)
      _ = (B : ℤ) * (T : ℤ)^(k+1) := by
        rw [pow_succ]
        ac_rfl

theorem horner_dyadic (B R t : ℕ) (ht : 1+R ≤ 2^t) (hB : 0 < B)
    (k n : ℕ) (hn : n < B^(k+1)) :
    ∃ P : ℤ[X], P.eval (B : ℤ) = (n : ℤ) ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ (R : ℤ) → |P.eval z| ≤ (B : ℤ) * 2^(t*k) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_mul] using
    horner_growth B R (2^t) ht hB k n hn

/-- With k+1 base-B digits, Horner evaluation costs at most k factors of 2^R. -/
theorem horner (B R : ℕ) (hB : 0 < B) (k n : ℕ) (hn : n < B^(k+1)) :
    ∃ P : ℤ[X], P.eval (B : ℤ) = (n : ℤ) ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ (R : ℤ) → |P.eval z| ≤ (B : ℤ) * 2^(R*k) := by
  exact horner_dyadic B R R (by rw [add_comm]; exact Nat.lt_two_pow_self) hB k n hn

/-- The strict radix bound covers both endpoints ±2^s, even when d divides s. -/
theorem scalar_at (d s t : ℕ) (ht : 1 + 4*d ≤ 2^t) (hd : 2 ≤ d) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 4*(d : ℤ) → |P.eval z| ≤ (2 : ℤ)^((s+d)/d + t*d) := by
  let m := (s+d)/d
  have hd' : 0 < d := by omega
  have hs : s < m*d := by
    have lt := Nat.lt_div_mul_add (a := s+d) hd'
    unfold m
    omega
  let n := |x|.toNat
  have hn : (n : ℤ) = |x| := Int.toNat_of_nonneg (abs_nonneg x)
  have hn' : n ≤ 2^s := by
    have le := hn.le.trans hx
    exact_mod_cast le
  have small : n < (2^m : ℕ)^(d-1+1) := by
    rw [Nat.sub_add_cancel hd', ← pow_mul]
    exact hn'.trans_lt (Nat.pow_lt_pow_right (by decide) hs)
  obtain ⟨P,he,hdeg,hp⟩ := horner_dyadic (2^m) (4*d) t ht (by positivity) (d-1) n small
  have bound (z : ℤ) (hz : |z| ≤ 4*(d : ℤ)) :
      |P.eval z| ≤ (2 : ℤ)^(m + t*d) := by
    have h := hp z (by exact_mod_cast hz)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at h
    exact h.trans (pow_le_pow_right₀ (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le d 1)) _))
  rw [hn] at he
  rcases le_total 0 x with h | h
  · exact ⟨P, he.trans (abs_of_nonneg h), hdeg, bound⟩
  · refine ⟨-P, ?_, ?_, ?_⟩
    · rw [eval_neg, he, abs_of_nonpos h, neg_neg]
    · rw [natDegree_neg]
      exact hdeg
    · intro z hz
      rw [eval_neg, abs_neg]
      exact bound z hz

/-- The strict radix bound covers both endpoints ±2^s, even when d divides s. -/
theorem scalar (d s : ℕ) (hd : 2 ≤ d) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 4*(d : ℤ) → |P.eval z| ≤ (2 : ℤ)^((s+d)/d + 4*d*d) := by
  exact scalar_at d s (4*d) (by rw [add_comm]; exact Nat.lt_two_pow_self) hd x hx

theorem scalar_log (a s : ℕ) (ha : 1 ≤ a) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    let d := (2 : ℕ)^a
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 4*(d : ℤ) → |P.eval z| ≤ (2 : ℤ)^((s+d)/d + (a+3)*d) := by
  have hd : 2 ≤ (2 : ℕ)^a := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have ht : 1 + 4*2^a ≤ (2 : ℕ)^(a+3) := by
    rw [pow_add, show (2 : ℕ)^3 = 8 by decide]
    omega
  exact scalar_at (2^a) s (a+3) ht hd x hx

#print axioms horner_growth
#print axioms horner_dyadic
#print axioms scalar_at
#print axioms scalar_log
#print axioms horner
#print axioms scalar
end PrimeOrb.DigitPolynomial29
