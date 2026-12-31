import Deletion31
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace E31.Deletion
open Finset ArithmeticFunction

open Classical in
def mask (Q : Finset ℕ) (h : ℤ → ℂ) (n : ℤ) :=
  if ∀ p ∈ Q, ¬(p : ℤ) ∣ n then h n else 0

theorem mask_period {Q : Finset ℕ} {h : ℤ → ℂ} {c : ℕ}
    (hQ : ∀ p ∈ Q, p ∣ c) (hp : Function.Periodic h (c : ℤ)) :
    Function.Periodic (mask Q h) (c : ℤ) := by
  intro n
  have eq : (∀ p ∈ Q, ¬(p : ℤ) ∣ n + c) ↔ (∀ p ∈ Q, ¬(p : ℤ) ∣ n) := by
    constructor
    · intro u p hq hd
      exact u p hq (dvd_add hd (Int.natCast_dvd_natCast.mpr (hQ p hq)))
    intro u p hq hd
    exact u p hq (by simpa using dvd_sub hd (Int.natCast_dvd_natCast.mpr (hQ p hq)))
  simp only [mask, eq, hp n]

theorem mask_le (Q : Finset ℕ) {h : ℤ → ℂ} (hh : ∀ n, ‖h n‖ ≤ 1) (n : ℤ) :
    ‖mask Q h n‖ ≤ 1 := by
  unfold mask
  split
  · exact hh n
  simp

theorem mask_eq {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (h : ℤ → ℂ) (n : ℕ) :
    mask Q h n = if n.Coprime (∏ p ∈ Q, p) then h n else 0 := by
  have eq : (∀ p ∈ Q, ¬(p : ℤ) ∣ (n : ℤ)) ↔ n.Coprime (∏ p ∈ Q, p) := by
    simp only [Nat.coprime_prod_right_iff, Int.natCast_dvd_natCast]
    exact forall_congr' fun p => forall_congr' fun hp =>
      ((hQ p hp).coprime_iff_not_dvd.symm.trans Nat.coprime_comm)
  simp only [mask, eq]

theorem mask_sum {P Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p)
    (a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime (∏ p ∈ P, p) ∧ n.Coprime (∏ p ∈ Q, p)),
        (a n : ℂ) * h n) =
    partialSum (cut (fun n => n.Coprime (∏ p ∈ P, p)) a) (mask Q h) N := by
  rw [sum_filter, partialSum]
  refine sum_congr rfl fun n _ => ?_
  rw [mask_eq hQ, cut_apply]
  split
  · rename_i hboth
    rw [ite_eq_left hboth.1, ite_eq_left hboth.2]
  · rename_i hboth
    split
    · rename_i hm
      rw [ite_eq_right (fun hn => hboth ⟨hm, hn⟩), mul_zero]
    · rw [Complex.ofReal_zero, zero_mul]
/-- All primes in Q divide the modulus and cost no Euler factors.
    Retain the hard truncation on d for the remaining factors. -/
theorem free_mask {a b : ArithmeticFunction ℝ} (ha : a.IsMultiplicative)
    (hb : b.IsMultiplicative) (hi : b*a = 1)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0)
    (hs : Sharp a) (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ p ∈ Q, Nat.Prime p) {c : ℕ} (hc : 0 < c) (hd : ∀ p ∈ Q, p ∣ c)
    {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (hh : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime (∏ p ∈ P, p) ∧ n.Coprime (∏ p ∈ Q, p)),
        (a n : ℂ) * h n‖ ≤
      c * Real.sqrt X * ∑ d ∈ ((∏ p ∈ P, p)^2).divisors.filter (fun d => d ≤ ⌊X⌋₊),
        cost c b d := by
  rw [mask_sum hQ]
  refine (truncated_bound ha hb hi hdeg hs P hP hc (mask_period hd hp) (mask_le Q hh) _).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hX)) (by positivity)
  apply sum_nonneg
  intro d _
  change 0 ≤ |b d| / (Real.sqrt d * Nat.gcd c d)
  positivity

#print axioms mask_period
#print axioms mask_le
#print axioms mask_eq
#print axioms mask_sum
#print axioms free_mask
end E31.Deletion



