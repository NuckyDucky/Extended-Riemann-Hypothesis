import OrbDigitPolynomial29
import OrbDigitGrowth29

namespace PrimeOrb.DigitPolynomial29
open Polynomial Finset

/-- Separate the leading digit from the lower digits throughout Horner evaluation. -/
theorem horner_series (B L : ℕ) (R : ℤ) (hR : 0 ≤ R) (hB : 0 < B) (hL : B ≤ 2*L)
    (k n : ℕ) (hn : n ≤ L*B^k) :
    ∃ P : ℤ[X], P.eval (B : ℤ) = (n : ℤ) ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ R →
        |P.eval z| ≤ (L:ℤ)*R^k + 2*(L:ℤ)*(∑ j ∈ range k, R^j) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at hn
    refine ⟨C (n : ℤ), eval_C, by simp, ?_⟩
    intro z _
    simpa [abs_of_nonneg (Int.natCast_nonneg n)] using (show (n:ℤ) ≤ L by exact_mod_cast hn)
  | succ k ih =>
    have hq : n / B ≤ L*B^k := by
      apply Nat.div_le_of_le_mul
      rw [pow_succ',mul_left_comm L B] at hn
      exact hn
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
    have hrem : ((n % B : ℕ) : ℤ) ≤ 2*(L:ℤ) := by
      exact_mod_cast (Nat.mod_lt n hB).le.trans hL
    rw [eval_add, eval_C, eval_mul, eval_X]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Int.natCast_nonneg (n % B)), abs_mul]
    refine (add_le_add hrem (mul_le_mul hz (hp z hz) (abs_nonneg _) hR)).trans ?_
    rw [geom_sum_succ, pow_succ R k]
    exact le_of_eq (by ring)

theorem centered_strict {k : ℕ} (hk : 6 ≤ k) {R : ℤ} (hR : R = 2*(k:ℤ))
    {L : ℤ} (hL : 0 < L) :
    2*(L*R^k + 2*L*(∑ j ∈ range k, R^j)) < L*(R+2)^k := by
  apply (mul_lt_mul_iff_left₀ (by omega : 0 < R-1)).mp
  have hg := congrArg (fun v : ℤ => L*v) (geom_sum_mul R k)
  linarith only [hg, mul_le_mul_of_nonneg_left (centered_growth hk hR) hL.le, hL]

/-- Two full bits below the original height, strictly, for d at least eight. -/
theorem scalar_wide (a s : ℕ) (ha : 3 ≤ a) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    let d := (2 : ℕ)^a
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 2*(d : ℤ)-2 →
        |P.eval z| < (2 : ℤ)^(s/d+(a+1)*(d-1)-1) := by
  let d := (2 : ℕ)^a
  have hd : 8 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hp : 0 < d := by omega
  let m := (s+d)/d
  have hm : m = s/d+1 := Nat.add_div_right s hp
  have hs : s < m*d := by
    have lt := Nat.lt_div_mul_add (a := s+d) hp
    unfold m
    omega
  have cap : s ≤ s/d + m*(d-1) := by
    have e : m*d = m*(d-1)+m := by
      rw [← Nat.mul_succ, show (d-1).succ = d by omega]
    omega
  have lead : (2 : ℕ)^m ≤ 2 * 2^(s/d) := by rw [hm,pow_succ']
  let n := |x|.toNat
  have hn : (n : ℤ) = |x| := Int.toNat_of_nonneg (abs_nonneg x)
  have hsmall : n ≤ 2^(s/d) * (2^m : ℕ)^(d-1) := by
    rw [← pow_mul, ← pow_add]
    have hle : n ≤ 2^s := by exact_mod_cast hn.le.trans hx
    exact hle.trans (Nat.pow_le_pow_right (by decide) cap)
  let R := 2*(d:ℤ)-2
  have hr : R = 2*((d-1:ℕ):ℤ) := by unfold R; omega
  obtain ⟨P,he,hdeg,hb⟩ := horner_series (2^m) (2^(s/d)) R (by omega)
    (by positivity) lead (d-1) n hsmall
  have bound (z : ℤ) (hz : |z| ≤ 2*(d:ℤ)-2) :
      |P.eval z| < (2:ℤ)^(s/d+(a+1)*(d-1)-1) := by
    have ht := centered_strict (by omega : 6 ≤ d-1) hr
      (by positivity : (0:ℤ) < ((2^(s/d):ℕ):ℤ))
    have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb z hz) (by decide : (0:ℤ) ≤ 2)) ht
    have hR : R+2 = (2:ℤ)^(a+1) := by
      unfold R d
      rw [sub_add_cancel,Nat.cast_pow,Nat.cast_ofNat,pow_succ']
    rw [hR,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add] at h
    have hpos : 1 ≤ s/d+(a+1)*(d-1) := by
      have : 0 < (a+1)*(d-1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.le_trans this (Nat.le_add_left _ _)
    apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ) < 2)).mp
    rw [← pow_succ', Nat.sub_add_cancel hpos]
    exact h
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

#print axioms horner_series
#print axioms centered_strict
#print axioms scalar_wide
end PrimeOrb.DigitPolynomial29
