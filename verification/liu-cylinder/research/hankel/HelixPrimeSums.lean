import HelixBase

/-! Divisor sums at the two levels used by the first delayed pair. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset

theorem double_sum (k : ℕ) (f : ℕ → ℕ) :
    (∑ n ∈ (2*3^k : ℕ).divisors, f n) =
      (∑ j ∈ range (k+1), f (3^j)) + ∑ j ∈ range (k+1), f (2*3^j) := by
  let S := (3^k:ℕ).divisors
  have hd (x : ℕ) : x ∈ S ↔ x ∣ 3^k := by
    simp [S,Nat.mem_divisors]
  have hdis : Disjoint S (S.image (2*·)) := by
    rw [Finset.disjoint_left]
    intro n hn h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have he := (dvd_mul_right 2 j).trans ((hd _).mp hn)
    exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow he)
  have he : (2*3^k:ℕ).divisors = S ∪ S.image (2*·) := by
    ext n
    simp only [Nat.mem_divisors,mem_union,mem_image,hd]
    constructor
    · rintro ⟨h,_⟩
      by_cases hn : 2 ∣ n
      · obtain ⟨r,rfl⟩ := hn
        exact Or.inr ⟨r,Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h,rfl⟩
      exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left h)
    · refine fun h => ⟨?_,by positivity⟩
      rcases h with h|⟨r,h,rfl⟩
      · exact dvd_mul_of_dvd_right h _
      · exact mul_dvd_mul_left _ h
  rw [he,sum_union hdis,sum_image (fun _ _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)]
  unfold S
  rw [Nat.sum_divisors_prime_pow Nat.prime_three,
    Nat.sum_divisors_prime_pow (f:=fun n => f (2*n)) Nat.prime_three]

theorem basic_power (k : ℕ) : baseCount (3^(k+2)) = 0 := by
  have hp : 9 ∣ 3^(k+2) := by rw [pow_add];exact dvd_mul_left _ _
  simp [baseCount,keep,show 3 ∣ 3^(k+2) by omega,show 3^(k+2) ≠ 3 by omega]

theorem basic_double (k : ℕ) : baseCount (2*3^(k+1)) = 0 := by
  have hp : 6 ∣ 2*3^(k+1) := by
    refine ⟨3^k,?_⟩
    rw [pow_succ]
    ring
  simp [baseCount,keep,show 3 ∣ 2*3^(k+1) by omega,show 2*3^(k+1) ≠ 3 by omega]

theorem start_power (k : ℕ) : total 0 (3^k) = 1 + (if k = 0 then 0 else 1) := by
  rw [start_sum (by positivity), Nat.sum_divisors_prime_pow Nat.prime_three]
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_ne_zero,ite_false]
    induction k with
    | zero => decide
    | succ k ih => rw [sum_range_succ,basic_power,add_zero,ih]

theorem start_double (k : ℕ) : total 0 (2*3^k) = 2 + (if k = 0 then 0 else 1) := by
  have hh (k : ℕ) : (∑ j ∈ range (k+1), baseCount (2*3^j)) = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [sum_range_succ,basic_double,add_zero,ih]
  have hb := start_power k
  rw [start_sum (by positivity),Nat.sum_divisors_prime_pow Nat.prime_three] at hb
  rw [start_sum (by positivity),double_sum,hb,hh]
  omega

#print axioms double_sum
#print axioms start_power
#print axioms start_double
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
