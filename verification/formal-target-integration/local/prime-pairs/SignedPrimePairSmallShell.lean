import SignedPrimePairCells

/-! A check on the finite cubic test, independent of the large TSV.
For 337 ≤ p ≤ 673 every composite has a divisor from 2 through 26.
The candidates are precisely the integers in that range congruent to 1 modulo 12.
The weights are 8(1 - number of roots of X^3-X-1) log p. -/
namespace FieldTarget.PrimePairs.SmallShell
open Finset

def trial (p : ℕ) : Bool :=
  (List.range 25).all fun j => p % (j+2) != 0

def roots (p : ℕ) : ℕ :=
  ((List.range p).filter fun x => x^3 % p == (x+1) % p).length

def table : List (ℕ × ℕ) :=
  (((List.range 29).map fun j => 337 + 12*j).filter trial).map fun p => (p,roots p)

set_option maxRecDepth 20000 in
theorem cubic_table : table =
    [(337,1),(349,0),(373,1),(397,0),(409,0),(421,1),(433,1),(457,1),
     (541,0),(577,0),(601,0),(613,1),(661,1),(673,0)] := by
  decide +kernel

theorem active_primes :
    ((table.filter fun v => v.2 != 1).map Prod.fst).toFinset =
      ({349,397,409,541,577,601,673} : Finset ℕ) := by
  simp only [cubic_table]
  decide

theorem positive_ratio :
    let s := ((table.filter fun v => v.2 != 1).map Prod.fst).toFinset
    6 * (∑ p ∈ s, (8 * Real.log p)^2) < (∑ p ∈ s, 8 * Real.log p)^2 := by
  let s := ((table.filter fun v => v.2 != 1).map Prod.fst).toFinset
  have hs : s = ({349,397,409,541,577,601,673} : Finset ℕ) := active_primes
  have hcard : s.card = 7 := by rw [hs]; decide
  have hb : ∀ p ∈ s, 349 ≤ p ∧ p ≤ 673 := by rw [hs]; decide
  have hc : 6 * Real.log 673 < 7 * Real.log 349 := by
    have h := Real.log_lt_log (by norm_num : 0 < (673:ℝ)^6)
        (by norm_num : (673:ℝ)^6 < 349^7)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    exact h
  let S := ∑ p ∈ s, 8 * Real.log p
  have hlo : 7 * (8 * Real.log 349) ≤ S := by
    have hz : ∑ _p ∈ s, 8 * Real.log 349 ≤ S := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (hb p hp).1)
    rw [sum_const,nsmul_eq_mul,hcard] at hz
    norm_num at hz
    exact hz
  have hS : 6 * (8 * Real.log 673) < S := by linarith only [hc,hlo]
  have hpos : 0 < S := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 673)]
  have hd : ∑ p ∈ s, (8 * Real.log p)^2 ≤ (8 * Real.log 673)*S := by
    dsimp only [S]
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by have := (hb p hp).1; omega)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hp0 (by exact_mod_cast (hb p hp).2))
      (by norm_num)
  change 6 * (∑ p ∈ s, (8 * Real.log p)^2) < S^2
  linarith only [hd,mul_lt_mul_of_pos_right hS hpos]

end FieldTarget.PrimePairs.SmallShell

#print axioms FieldTarget.PrimePairs.SmallShell.cubic_table
#print axioms FieldTarget.PrimePairs.SmallShell.active_primes
#print axioms FieldTarget.PrimePairs.SmallShell.positive_ratio
