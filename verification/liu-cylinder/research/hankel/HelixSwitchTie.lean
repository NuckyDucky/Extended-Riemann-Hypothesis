import HelixSwitchSquare

/-! The two-axis agreement count ties exactly at the same half-heights
as the zero-axis residual count. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}

theorem odd_obstruction (hN : 0 < N) (p : ℕ) (hp : p.Prime) (hr : p%3 = 2)
    (ho : Odd (N.factorization p)) : excess 0 N = 0 := by
  have hd : p ∣ N := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at ho
    exact (Nat.not_even_iff_odd.mpr ho) ⟨0,rfl⟩
  exact (tie_iff hN).mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne'⟩,hr,ho⟩

theorem paired_obstruction {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : excess 0 (a*b) = 0) : excess 0 a * excess 0 b = 0 := by
  obtain ⟨p,hp,hr,ho⟩ := (tie_iff (mul_pos ha hb)).mp h
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_mul ha.ne' hb.ne'] at ho
  change Odd (a.factorization p + b.factorization p) at ho
  by_cases ea : Even (a.factorization p)
  · have ob : Odd (b.factorization p) := Nat.not_even_iff_odd.mp
      (fun eb => (Nat.not_even_iff_odd.mpr ho) (ea.add eb))
    rw [odd_obstruction hb p hprime hr ob,mul_zero]
  · rw [odd_obstruction ha p hprime hr (Nat.not_even_iff_odd.mp ea),zero_mul]

theorem switch_tie (hm : 0 < m) :
    switchCount 2 m = 0 ↔ excess 0 m = 0 := by
  constructor
  · intro h
    exact le_antisymm ((switch_lower hm).trans_eq h) (base_nonneg hm)
  · intro h
    rw [switch_square hm]
    apply sum_eq_zero
    intro t ht
    apply paired_obstruction (Nat.pos_of_mem_divisors ht) (div_pos' ht)
    rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp ht).1]

theorem switch_two (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    0 ≤ agreement 2 (3^k*m) ∧
    (agreement 2 (3^k*m) = 0 ↔ ∃ p ∈ m.primeFactors, p%3 = 2 ∧ Odd (m.factorization p)) := by
  rw [agreement_strip _ _ hm h3,← switch_eq _ hm h3,switch_tie hm,tie_iff hm]
  exact ⟨(base_nonneg hm).trans (switch_lower hm),Iff.rfl⟩

#print axioms switch_tie
#print axioms switch_two
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
