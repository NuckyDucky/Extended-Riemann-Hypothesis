import HelixSwitchStep

/-! Removing the powers of three preserves the signed count of agreements.
Only primes away from three enter the comparison. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}

theorem unit_divisors (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    (3^k*m).divisors.filter (fun t => ¬3 ∣ t) = m.divisors := by
  ext t
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,ht⟩
    exact ⟨((Nat.prime_three.coprime_iff_not_dvd.mpr ht).symm.pow_right k).dvd_of_dvd_mul_left hd,
      hm.ne'⟩
  · rintro ⟨hd,_⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd _,by positivity⟩,fun h => h3 (dvd_trans h hd)⟩

theorem unit_quotient (h3 : ¬3 ∣ m) (ht : t ∈ m.divisors) : ¬3 ∣ m/t := by
  intro hh
  exact h3 (dvd_trans hh ⟨t,(Nat.div_mul_cancel (Nat.mem_divisors.mp ht).1).symm⟩)

theorem agreement_strip (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    agreement d (3^k*m) = agreement d m := by
  induction d generalizing m with
  | zero =>
    rw [agreement_zero (by positivity),unit_divisors k hm h3,agreement_zero hm]
    have h := unit_divisors 0 hm h3
    simp only [pow_zero,one_mul] at h
    rw [h]
  | succ d ih =>
    rw [agreement_step d (by positivity),agreement_step d hm]
    have hu := unit_divisors k hm h3
    have hs : m.divisors ⊆ (3^k*m).divisors := hu ▸ filter_subset _ _
    calc
      _ = ∑ t ∈ m.divisors, chi t * agreement d (3^k*m/t) := by
        symm
        apply sum_subset hs
        intro t ht h
        have hdiv : 3 ∣ t := by
          by_contra hn
          exact h (hu ▸ mem_filter.mpr ⟨ht,hn⟩)
        rw [(chi_zero t).mpr hdiv,zero_mul]
      _ = _ := by
        apply sum_congr rfl
        intro t ht
        rw [Nat.mul_div_assoc _ (Nat.mem_divisors.mp ht).1,ih (div_pos' ht) (unit_quotient h3 ht)]

def switchCount : ℕ → ArithmeticFunction ℤ
  | 0 => (zeta : ArithmeticFunction ℤ) ^ 2
  | d+1 => turnChar * switchCount d

theorem switch_eq (d : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    switchCount d m = agreement d m := by
  induction d generalizing m with
  | zero =>
    rw [switchCount,floor_zeta,floorCount,agreement_zero hm]
    have h := unit_divisors 0 hm h3
    simp only [pow_zero,one_mul] at h
    rw [h]
    calc
      _ = ∑ _t ∈ m.divisors, (1:ℤ) :=
        sum_congr rfl fun _ ht => floor_one_axis (Nat.pos_of_mem_divisors ht)
      _ = _ := by simp
  | succ d ih =>
    rw [switchCount,divisor_product,agreement_step d hm]
    apply sum_congr rfl
    intro t ht
    rw [ih (div_pos' ht) (unit_quotient h3 ht)]
    rfl

#print axioms agreement_strip
#print axioms switch_eq
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
