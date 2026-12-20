import HelixVisible

/-! On a product of distinct primes congruent to two modulo three,
the two cardinalities are determined by two perfect powers. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem thin_entry (hm : 0 < m) (ht : thin m) {p : ℕ} (hp : p ∈ m.primeFactors) :
    m.factorization p = 1 ∧ chi p = -1 := by
  have h := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have ⟨he,h2⟩ := ht p h hd
  have hl := h.factorization_pos_of_dvd hm.ne' hd
  have hu := mt (h.pow_dvd_iff_le_factorization hm.ne').mpr h2
  exact ⟨by omega,by simp [chi,he]⟩

theorem thin_floor (d : ℕ) (hm : 0 < m) (ht : thin m) :
    floorCount (d+1) m = (d+1:ℤ) ^ m.primeFactors.card := by
  rw [floor_formula _ hm,← prod_const]
  apply prod_congr rfl
  intro p hp
  have he : (1+d).choose d = 1+d := by
    rw [← Nat.choose_symm (show d ≤ 1+d by omega),show 1+d-d=1 by omega,Nat.choose_one_right]
  rw [(thin_entry hm ht hp).1,bin,he]
  push_cast
  ring

theorem thin_chi (hm : 0 < m) (ht : thin m) :
    chi m = (-1:ℤ) ^ m.primeFactors.card := by
  have hc : turnChar.IsMultiplicative := ⟨by decide,fun {_ _} _ => chi_mul _ _⟩
  change turnChar m = _
  rw [IsMultiplicative.multiplicative_factorization _ hc hm.ne',
    Finsupp.prod,Nat.support_factorization,← prod_const]
  apply prod_congr rfl
  intro p hp
  rw [(thin_entry hm ht hp).1,pow_one]
  exact (thin_entry hm ht hp).2

theorem thin_difference (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) (ht : thin m) :
    agreement (d+3) (3^k*m) = (-(d+1:ℤ)) ^ m.primeFactors.card := by
  have he := (paired_floor d k hm h3).2.mpr ht
  have hu : chi m * chi m = 1 := by
    rcases chi_unit h3 with h|h <;> rw [h] <;> decide
  rw [thin_floor d hm ht] at he
  rw [neg_eq_neg_one_mul (d+1:ℤ),mul_pow,← thin_chi hm ht,he,← mul_assoc,hu,one_mul]

#print axioms thin_floor
#print axioms thin_chi
#print axioms thin_difference
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
