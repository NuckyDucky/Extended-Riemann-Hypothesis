import OrbDigitPolynomial29

/-! Uniform height saving from the leading digit alone. -/
namespace PrimeOrb.DigitPolynomial29
open Polynomial

/-- A leading digit at most L pays for later digits below B ≤ 2L
if the growth factor covers R+2 at each Horner step. -/
theorem horner_leading (B L R T : ℕ) (hB : 0 < B) (hL : B ≤ 2*L)
    (ht : 2+R ≤ T) (k n : ℕ) (hn : n ≤ L*B^k) :
    ∃ P : ℤ[X], P.eval (B : ℤ) = (n : ℤ) ∧ P.natDegree ≤ k ∧
      ∀ z : ℤ, |z| ≤ (R : ℤ) → |P.eval z| ≤ (L : ℤ) * (T : ℤ)^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at hn
    refine ⟨C (n : ℤ), eval_C, by simp, ?_⟩
    intro z _
    rw [eval_C, abs_of_nonneg (Int.natCast_nonneg n), pow_zero, mul_one]
    exact_mod_cast hn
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
    have ht0 : 0 < T := by omega
    have hrem : ((n % B : ℕ) : ℤ) ≤ 2 * ((L : ℤ) * (T : ℤ)^k) := by
      have le : n % B ≤ 2 * (L * T^k) :=
        (Nat.mod_lt n hB).le.trans (hL.trans
          (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by positivity))))
      exact_mod_cast le
    have fac : (2 : ℤ) + (R : ℤ) ≤ T := by exact_mod_cast ht
    rw [eval_add, eval_C, eval_mul, eval_X]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Int.natCast_nonneg (n % B)), abs_mul]
    refine (add_le_add hrem (mul_le_mul hz (hp z hz) (abs_nonneg _) (Int.natCast_nonneg R))).trans ?_
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right fac (by positivity : 0 ≤ (L : ℤ) * (T : ℤ)^k)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ac_rfl)

/-- Same radix and centered nodes as scalar_centered, saving one exponent bit. -/
theorem scalar_sharp (a s : ℕ) (ha : 1 ≤ a) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    let d := (2 : ℕ)^a
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 2*(d : ℤ)-2 →
        |P.eval z| ≤ (2 : ℤ)^(s/d+(a+1)*(d-1)) := by
  let d := (2 : ℕ)^a
  have hd : 2 ≤ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ha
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
  have step : 2 + (2*d-2) ≤ (2 : ℕ)^(a+1) := by
    rw [pow_succ]
    change 2 + (2*d-2) ≤ d*2
    omega
  let n := |x|.toNat
  have hn : (n : ℤ) = |x| := Int.toNat_of_nonneg (abs_nonneg x)
  have hsmall : n ≤ 2^(s/d) * (2^m : ℕ)^(d-1) := by
    rw [← pow_mul, ← pow_add]
    have hle : n ≤ 2^s := by exact_mod_cast hn.le.trans hx
    exact hle.trans (Nat.pow_le_pow_right (by decide) cap)
  obtain ⟨P,he,hdeg,hb⟩ := horner_leading (2^m) (2^(s/d)) (2*d-2) (2^(a+1))
    (by positivity) lead step (d-1) n hsmall
  have bound (z : ℤ) (hz : |z| ≤ 2*(d:ℤ)-2) :
      |P.eval z| ≤ (2:ℤ)^(s/d+(a+1)*(d-1)) := by
    have h := hb z (by omega)
    rw [pow_add, pow_mul]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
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

#print axioms horner_leading
#print axioms scalar_sharp
end PrimeOrb.DigitPolynomial29
