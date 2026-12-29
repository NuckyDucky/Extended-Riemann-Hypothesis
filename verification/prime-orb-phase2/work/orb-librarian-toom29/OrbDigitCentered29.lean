import OrbDigitPolynomial29

namespace PrimeOrb.DigitPolynomial29
open Polynomial

/-- The centered nodes in DualLong.md use d−1 Horner steps. The extra
radix bit retains both signed endpoints even when d divides s. -/
theorem scalar_centered (a s : ℕ) (ha : 1 ≤ a) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    let d := (2 : ℕ)^a
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 2*(d : ℤ)-2 →
        |P.eval z| ≤ (2 : ℤ)^(s/d+1+(a+1)*(d-1)) := by
  let d := (2 : ℕ)^a
  have hd : 2 ≤ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hp : 0 < d := by omega
  let m := (s+d)/d
  have hm : m = s/d+1 := Nat.add_div_right s hp
  have hs : s < m*d := by
    have h := Nat.lt_div_mul_add (a := s+d) hp
    unfold m
    omega
  have ht : 1+(2*d-2) ≤ 2^(a+1) := by
    rw [pow_succ]
    change 1+(2*d-2) ≤ d*2
    omega
  let n := |x|.toNat
  have hn : (n : ℤ) = |x| := Int.toNat_of_nonneg (abs_nonneg x)
  have hsmall : n < (2^m : ℕ)^(d-1+1) := by
    rw [Nat.sub_add_cancel hp, ← pow_mul]
    have hle : n ≤ 2^s := by exact_mod_cast hn.le.trans hx
    exact hle.trans_lt (Nat.pow_lt_pow_right (by decide) hs)
  obtain ⟨P,he,hdeg,hb⟩ := horner_dyadic (2^m) (2*d-2) (a+1) ht
    (by positivity) (d-1) n hsmall
  have bound (z : ℤ) (hz : |z| ≤ 2*(d:ℤ)-2) :
      |P.eval z| ≤ (2:ℤ)^(s/d+1+(a+1)*(d-1)) := by
    have h := hb z (by omega)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, hm] at h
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

#print axioms scalar_centered
end PrimeOrb.DigitPolynomial29
