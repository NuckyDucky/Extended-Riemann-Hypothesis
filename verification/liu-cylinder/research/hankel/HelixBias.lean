import HelixExcess
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.Ring.GeomSum

/-! An Euler product for the signed grid count, including its exact tie rule
in dimension zero. The local contributions are nonnegative. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction

def turnChar : ArithmeticFunction ℤ := ⟨chi,by decide⟩

def tilt : ℕ → ArithmeticFunction ℤ
  | 0 => turnChar * (zeta : ArithmeticFunction ℤ)
  | d+1 => tilt d * (zeta : ArithmeticFunction ℤ)

theorem tilt_mult (d : ℕ) : (tilt d).IsMultiplicative := by
  have hm : turnChar.IsMultiplicative := ⟨by decide,fun {_ _} _ => chi_mul _ _⟩
  induction d with
  | zero => exact hm.mul isMultiplicative_zeta.natCast
  | succ d ih => exact ih.mul isMultiplicative_zeta.natCast

theorem tilt_eq (d : ℕ) {N : ℕ} (hN : 0 < N) : tilt d N = excess d N := by
  induction d generalizing N with
  | zero =>
    rw [tilt,coe_mul_zeta_apply,excess_zero hN]
    rfl
  | succ d ih =>
    rw [tilt,coe_mul_zeta_apply,excess_step d hN]
    exact sum_congr rfl fun _ ht => ih (Nat.pos_of_mem_divisors ht)

theorem excess_prod (d : ℕ) {N : ℕ} (hN : 0 < N) :
    excess d N = ∏ p ∈ N.primeFactors, excess d (p ^ N.factorization p) := by
  rw [← tilt_eq d hN,IsMultiplicative.multiplicative_factorization _ (tilt_mult d) hN.ne',
    Finsupp.prod,Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  exact tilt_eq d (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

theorem chi_pow (p j : ℕ) : chi (p^j) = chi p ^ j := by
  induction j with
  | zero => rw [pow_zero,pow_zero];decide
  | succ j ih => rw [pow_succ,chi_mul,ih,pow_succ]

def localBias (p k : ℕ) : ℤ :=
  if p % 3 = 0 then 1 else if p % 3 = 1 then k+1 else if Even k then 1 else 0

theorem local_rule {p : ℕ} (hp : p.Prime) (k : ℕ) :
    excess 0 (p^k) = localBias p k := by
  rw [excess_zero (pow_pos hp.pos _),Nat.sum_divisors_prime_pow hp]
  simp_rw [chi_pow]
  unfold localBias chi
  by_cases h0 : p % 3 = 0
  · simp [h0]
  by_cases h1 : p % 3 = 1
  · simp [h1]
  simp [h0,h1,neg_one_geom_sum,Nat.even_add_one]
  simp only [← Nat.not_even_iff_odd,ite_not]

theorem local_product {N : ℕ} (hN : 0 < N) :
    excess 0 N = ∏ p ∈ N.primeFactors, localBias p (N.factorization p) := by
  rw [excess_prod 0 hN]
  exact prod_congr rfl fun _ hp => local_rule (Nat.prime_of_mem_primeFactors hp) _

#print axioms tilt_mult
#print axioms excess_prod
#print axioms local_rule
#print axioms local_product
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
