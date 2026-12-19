import HelixMajority
import HelixBinomial

/-! A closed formula for the guaranteed excess and an exact test for equality. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N : ℕ}

theorem floor_zeta (d n : ℕ) :
    ((zeta : ArithmeticFunction ℤ)^d) n = floorCount d n := by
  induction d generalizing n with
  | zero => rw [pow_zero,ArithmeticFunction.one_apply,floorCount]
  | succ d ih =>
    rw [pow_succ,coe_mul_zeta_apply,floorCount]
    exact sum_congr rfl fun i _ => ih i

theorem floor_prime {p : ℕ} (hp : p.Prime) (d k : ℕ) :
    floorCount (d+1) (p^k) = (bin d k : ℤ) := by
  induction d generalizing k with
  | zero => simp [floor_one_axis (pow_pos hp.pos k),bin]
  | succ d ih =>
    rw [floorCount,Nat.sum_divisors_prime_pow hp,← bin_step d k,Nat.cast_sum]
    exact sum_congr rfl fun i _ => ih i

theorem floor_formula (d : ℕ) (hN : 0 < N) :
    floorCount (d+1) N = ∏ p ∈ N.primeFactors, (bin d (N.factorization p) : ℤ) := by
  have hm (r : ℕ) : ((zeta : ArithmeticFunction ℤ)^r).IsMultiplicative := by
    induction r with
    | zero => rw [pow_zero];exact isMultiplicative_one
    | succ r ih => rw [pow_succ];exact ih.mul isMultiplicative_zeta.natCast
  rw [← floor_zeta,IsMultiplicative.multiplicative_factorization _ (hm _) hN.ne',
    Finsupp.prod,Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  rw [floor_zeta,floor_prime (Nat.prime_of_mem_primeFactors hp)]

theorem sharp_step (d : ℕ) (hN : 0 < N) :
    floorCount (d+1) N = excess (d+1) N ↔
      ∀ t ∈ N.divisors, floorCount d t = excess d t := by
  rw [floorCount,excess_step d hN]
  exact sum_eq_sum_iff_of_le fun _ ht => excess_bound d (Nat.pos_of_mem_divisors ht)

theorem sharp_base (d : ℕ) (hN : 0 < N) :
    floorCount (d+1) N = excess (d+1) N ↔
      ∀ t ∈ N.divisors, floorCount 0 t = excess 0 t := by
  induction d generalizing N with
  | zero => exact sharp_step 0 hN
  | succ d ih =>
    rw [sharp_step _ hN]
    constructor
    · intro h
      exact (ih hN).mp (h N (Nat.mem_divisors.mpr ⟨dvd_refl _,hN.ne'⟩))
    · intro h t ht
      refine (ih (Nat.pos_of_mem_divisors ht)).mpr fun i hi => h i ?_
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hi).1
        (Nat.mem_divisors.mp ht).1,hN.ne'⟩

#print axioms floor_formula
#print axioms sharp_base
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
