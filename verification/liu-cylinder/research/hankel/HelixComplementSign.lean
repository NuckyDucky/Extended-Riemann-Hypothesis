import HelixSignSums

/-! Strip the 3-part of the height. Complementing a divisor of the
remaining part changes its sign by exactly the turn of that part. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {m t : ℕ} {e : ℤ}

theorem sign_without_three (k : ℕ) (hm : 0 < m) (he : e = 1 ∨ e = -1) :
    factorsOfSign (3^k*m) e = factorsOfSign m e := by
  ext t
  simp only [factorsOfSign,mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,ht⟩
    have h3 : ¬3 ∣ t := by
      intro hh
      have := (chi_zero t).mpr hh
      omega
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right k
    exact ⟨⟨hc.dvd_of_dvd_mul_left hd,hm.ne'⟩,ht⟩
  · rintro ⟨⟨hd,_⟩,ht⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd _,by positivity⟩,ht⟩

theorem complement_mem (hm : 0 < m) (he : e = 1 ∨ e = -1)
    (ht : t ∈ factorsOfSign m e) :
    m/t ∈ factorsOfSign m (chi m * e) := by
  obtain ⟨hd,hc⟩ := mem_filter.mp ht
  have eq := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have eq' := congrArg chi eq
  rw [chi_mul,hc] at eq'
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨t,eq.symm⟩,hm.ne'⟩,by
    rw [← eq'];rcases he with rfl|rfl <;> ring⟩

theorem complement_twice (ht : t ∈ factorsOfSign m e) : m/(m/t) = t := by
  have hd := (mem_filter.mp ht).1
  exact (Nat.eq_div_of_mul_eq_right (div_pos' hd).ne'
    (Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1)).symm

theorem floor_scale (d k : ℕ) (ht : 0 < t) (h3 : ¬3 ∣ t) :
    equalCount d (3*(3^k*t)) = bin d k * equalCount d (3*t) := by
  have hm (r : ℕ) : ((zeta : ArithmeticFunction ℤ)^r).IsMultiplicative := by
    induction r with
    | zero => rw [pow_zero];exact isMultiplicative_one
    | succ r ih => rw [pow_succ];exact ih.mul isMultiplicative_zeta.natCast
  have h := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left k
  have hf := (hm (d+1)).map_mul_of_coprime h
  rw [floor_zeta,floor_zeta,floor_zeta,floor_prime Nat.prime_three,
      ← quiet_floor d ht,← quiet_floor d (show 0 < 3^k*t by positivity)] at hf
  exact_mod_cast hf

#print axioms sign_without_three
#print axioms complement_mem
#print axioms floor_scale
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
