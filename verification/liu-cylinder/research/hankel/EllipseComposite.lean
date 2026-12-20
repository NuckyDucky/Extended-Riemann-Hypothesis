import EllipseInverse
import EllipseLogPaint
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
A finite identity for the two discriminant −23 forms. The cut L is arbitrary
between one and the bottom of the window. The weight on each shell is arbitrary.
The prime term uses the full signed principal representation count divided by four.
The analytic bound on the remaining sum is a separate question.
-/

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Product
open ArithmeticFunction S3Windows
open scoped Classical

def entry (t : ℝ) (n : ℕ) (z : ℕ × ℕ) : ℝ :=
  invCoeff false z.1 * coeff false z.2 * (Real.log z.2 - (1-t) * Real.log n) +
  2 * (invCoeff true z.1 * coeff true z.2 * (Real.log z.2 - (1-t) * Real.log n))

def low (t : ℝ) (L n : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal.filter (fun z => z.1 ≤ L), entry t n z

def high (t : ℝ) (L n : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal.filter (fun z => ¬z.1 ≤ L), entry t n z

def mixed (t : ℝ) (L n : ℕ) : ℝ :=
  if IsPrimePow n then 0 else high t L n

def higher (t : ℝ) (L n : ℕ) : ℝ :=
  if IsPrimePow n ∧ ¬n.Prime then low t L n else 0

def principalPrime (n : ℕ) : ℝ :=
  if n.Prime then (reps A n : ℝ) / 4 * Real.log n else 0

theorem full_entry (t : ℝ) {n : ℕ} (hn : n ≠ 1) :
    ∑ z ∈ n.divisorsAntidiagonal, entry t n z =
      Scott.EllipseLog.weighted (invCoeff false) (coeff false) n +
        2 * Scott.EllipseLog.weighted (invCoeff true) (coeff true) n := by
  unfold entry
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Scott.EllipseLog.center (inverse false) hn, Scott.EllipseLog.center (inverse true) hn]

theorem full_coprime (t : ℝ) {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
    ∑ z ∈ (a*b).divisorsAntidiagonal, entry t (a*b) z = 0 := by
  have hn : 1 < a*b := lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (by omega))
  rw [full_entry t hn.ne',
    Scott.EllipseLog.composite_zero (inv_multiplicative false) (multiplicative false)
      (inverse false) ha hb h,
    Scott.EllipseLog.composite_zero (inv_multiplicative true) (multiplicative true)
      (inverse true) ha hb h, mul_zero, add_zero]

theorem away_powers (t : ℝ) {n : ℕ} (hn : 1 < n) (h : ¬IsPrimePow n) :
    ∑ z ∈ n.divisorsAntidiagonal, entry t n z = 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p j hp hj =>
    exact (h ((isPrimePow_nat_iff _).2 ⟨p,j,hp,hj,rfl⟩)).elim
  | coprime a b ha hb hab _ _ => exact full_coprime t ha hb hab

theorem first_divisor {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) (h : L < p) :
    p.divisorsAntidiagonal.filter (fun z => z.1 ≤ L) = {(1,p)} := by
  ext ⟨d,k⟩
  simp only [Finset.mem_filter,Nat.mem_divisorsAntidiagonal,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd,_⟩,hle⟩
    have hdv : d ∣ p := ⟨k,hd.symm⟩
    rcases (Nat.dvd_prime hp).mp hdv with h1 | h2
    · subst d
      simp only [one_mul] at hd
      rw [hd]
    · exact (h.not_ge (h2 ▸ hle)).elim
  · intro hev
    obtain ⟨hd,hk⟩ := Prod.mk.inj hev
    rw [hd,hk]
    exact ⟨⟨one_mul p,hp.ne_zero⟩,hL⟩

theorem low_prime (t : ℝ) {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) (h : L < p) :
    low t L p = 6*t*principalPrime p := by
  unfold low principalPrime
  rw [first_divisor hp hL h,Finset.sum_singleton,ite_eq_left hp]
  simp only [entry,(inv_multiplicative false).map_one,(inv_multiplicative true).map_one]
  have he := principal hp.ne_zero
  rw [show coeff false p = 3/2 * (reps A p : ℝ) - 2 * coeff true p from eq_sub_of_add_eq he]
  ring

theorem balance (t : ℝ) {n L : ℕ} (hL : 1 ≤ L) (h : L < n) :
    mixed t L n + low t L n - higher t L n = 6*t*principalPrime n := by
  by_cases hp : n.Prime
  · have hpow : IsPrimePow n := (isPrimePow_nat_iff _).2 ⟨n,1,hp,by decide,pow_one n⟩
    simp [mixed,higher,hpow,hp,low_prime t hp hL h]
  by_cases hpow : IsPrimePow n
  · simp [mixed,higher,principalPrime,hp,hpow]
  have hz : low t L n + high t L n = 0 := by
    unfold low high
    rw [Finset.sum_filter_add_sum_filter_not]
    exact away_powers t (hL.trans_lt h) hpow
  simp only [mixed, higher, principalPrime, ite_eq_right hp, ite_eq_right hpow,
    ite_eq_right (show ¬(IsPrimePow n ∧ ¬n.Prime) from fun hh => hpow hh.1),mul_zero,sub_zero]
  exact (add_comm _ _).trans hz

theorem window (t : ℝ) (w : ℕ → ℝ) (s : Finset ℕ) {L : ℕ}
    (hL : 1 ≤ L) (hs : ∀ n ∈ s, L < n) :
    (∑ n ∈ s, w n * mixed t L n) + (∑ n ∈ s, w n * low t L n) -
      (∑ n ∈ s, w n * higher t L n) = 6*t*(∑ n ∈ s, w n * principalPrime n) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← mul_add,← mul_sub,balance t hL (hs n hn)]
  ring

theorem proper_prime_below {n p X : ℕ} (hpos : 0 < n) (hn : n < 2*X) (hc : ¬n.Prime)
    (hp : p.Prime) (h : p ∣ n) : p < X := by
  obtain ⟨k,rfl⟩ := h
  have hk : k ≠ 0 := by intro he; simp [he] at hpos
  have hne : k ≠ 1 := by
    intro he
    exact hc (by simpa [he] using hp)
  have hl : 2*p ≤ p*k := by rw [mul_comm 2]; exact Nat.mul_le_mul_left p (by omega)
  omega

#print axioms full_coprime
#print axioms away_powers
#print axioms low_prime
#print axioms balance
#print axioms window
#print axioms proper_prime_below
end FieldTarget.CylinderThesis.Ellipse.Product
