import DyadicCellArea
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable

/-! One polynomial has simple roots at all the residue-field elements
of all the odd primes in a dyadic cutoff cell. -/

namespace FieldTarget

open DyadicPrimeWindow Finset Polynomial

/-- A common exponent for the multiplicative groups of the cell primes. -/
def cellUnitExponent (m : ℕ) : ℕ :=
  ∏ q ∈ (cellIndices m).filter Nat.Prime, (q - 1)

theorem cellUnitExponent_pos (m : ℕ) : 0 < cellUnitExponent m := by
  unfold cellUnitExponent
  exact Finset.prod_pos fun q hq ↦ Nat.sub_pos_of_lt (mem_filter.mp hq).2.one_lt

private theorem cellPrime_not_dvd_pred {m p q : ℕ} (hm : 4 ≤ m)
    (hp : p ∈ (cellIndices m).filter Nat.Prime) (hq : q ∈ (cellIndices m).filter Nat.Prime) :
    ¬ p ∣ q - 1 := by
  obtain ⟨hpCell, hpPrime⟩ := mem_filter.mp hp
  obtain ⟨hqCell, hqPrime⟩ := mem_filter.mp hq
  have hpLo : m < 2 * p := (mem_filter.mp hpCell).2
  have hqHi : q < m + 1 := Finset.mem_range.mp (mem_filter.mp hqCell).1
  have hqLo : m < 2 * q := (mem_filter.mp hqCell).2
  have hqPos := hqPrime.one_lt
  rintro ⟨j, hj⟩
  have hj0 : j ≠ 0 := by intro h; rw [h, mul_zero] at hj; omega
  have hj2 : j < 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    rw [Nat.mul_comm p 2] at hmul
    omega
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  obtain ⟨a, ha⟩ := hpPrime.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hqPrime.odd_of_ne_two (by omega)
  omega

theorem cellPrime_not_dvd_unitExponent {m p : ℕ} (hm : 4 ≤ m)
    (hp : p ∈ (cellIndices m).filter Nat.Prime) : ¬ p ∣ cellUnitExponent m := by
  intro h
  obtain ⟨q, hq, hDvd⟩ :=
    ((mem_filter.mp hp).2.prime.dvd_finsetProd_iff (fun q : ℕ ↦ q - 1)).mp h
  exact cellPrime_not_dvd_pred hm hp hq hDvd

/-- This polynomial vanishes on every residue class at each prime in the
cell, with all its roots simple once the cutoff is at least four. -/
noncomputable def cellSquarefreePolynomial (m : ℕ) : ℤ[X] :=
  X * (X ^ cellUnitExponent m - 1)

theorem cellSquarefreePolynomial_isRoot {m p : ℕ} [Fact p.Prime]
    (hp : p ∈ (cellIndices m).filter Nat.Prime) (x : ZMod p) :
    ((cellSquarefreePolynomial m).map (Int.castRingHom (ZMod p))).IsRoot x := by
  simp only [Polynomial.IsRoot, cellSquarefreePolynomial, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eval_mul, eval_sub, eval_pow,
    eval_X, eval_one]
  by_cases hx : x = 0
  · rw [hx, zero_mul]
  · have hDvd : p - 1 ∣ cellUnitExponent m := Finset.dvd_prod_of_mem (fun q : ℕ ↦ q - 1) hp
    obtain ⟨j, h⟩ := hDvd
    rw [h, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, sub_self, mul_zero]

theorem cellSquarefreePolynomial_separable {m p : ℕ} [Fact p.Prime] (hm : 4 ≤ m)
    (hp : p ∈ (cellIndices m).filter Nat.Prime) :
    ((cellSquarefreePolynomial m).map (Int.castRingHom (ZMod p))).Separable := by
  simp only [cellSquarefreePolynomial, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  refine Polynomial.separable_X.mul ?_ ?_
  · simpa only [C_1] using Polynomial.separable_X_pow_sub_C' p (cellUnitExponent m)
      (1 : ZMod p) (cellPrime_not_dvd_unitExponent hm hp) one_ne_zero
  · refine ⟨X ^ (cellUnitExponent m - 1), -1, ?_⟩
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt (cellUnitExponent_pos m))]
    ring

#print axioms cellPrime_not_dvd_unitExponent
#print axioms cellSquarefreePolynomial_isRoot
#print axioms cellSquarefreePolynomial_separable

end FieldTarget
