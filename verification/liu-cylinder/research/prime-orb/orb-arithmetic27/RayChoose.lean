import RayScale
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum

/-! ## A lower bound for the parity sum from the middle binomial coefficient -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

def middle (n : ℕ) := n.choose (n/2)
def valuation (n : ℕ) (p : Prime) : ℝ := ((middle n).factorization p.val:ℝ)*loc p

lemma middle_lower (n : ℕ) : n*log 2 ≤ log ((n:ℝ)+1) + log (middle n) := by
  have a : 2^n ≤ (n+1)*middle n := by
    rw [← Nat.sum_range_choose]
    exact (sum_le_sum (s := range (n+1)) fun k _ => Nat.choose_le_middle k n).trans_eq
      (by rw [sum_const,card_range,smul_eq_mul]; rfl)
  have b : (2:ℝ)^n ≤ ((n:ℝ)+1)*middle n := by exact_mod_cast a
  have pos : 0 < middle n := Nat.choose_pos (Nat.div_le_self n 2)
  have le := log_le_log (by positivity) b
  rw [log_pow,log_mul (by positivity) (by positivity)] at le
  exact le

lemma middle_sum (x : ℝ) :
    (∑ p ∈ upTo x, valuation ⌊exp x⌋₊ p) = log (middle ⌊exp x⌋₊) := by
  let n := ⌊exp x⌋₊
  have hp : (∏ p ∈ upTo x, p.val^((middle n).factorization p.val)) = middle n := by
    refine Eq.trans (prod_subtype_eq_prod_filter (p := Nat.Prime) (s := range (n+1))
      (fun p : ℕ => p^((middle n).factorization p))) ?_
    refine Eq.trans ?_ (Nat.prod_pow_factorization_choose n (n/2) (Nat.div_le_self n 2))
    apply prod_subset (filter_subset _ _)
    intro k hk hn
    have h : ¬ k.Prime := fun a => hn (mem_filter.mpr ⟨hk,a⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ h,pow_zero]
  have eq : (∏ p ∈ upTo x, (p.val:ℝ)^((middle n).factorization p.val)) = (middle n:ℝ) :=
    by exact_mod_cast hp
  change _ = log (middle n)
  rw [← eq,log_prod (fun p _ => pow_ne_zero _ (ppos p).ne')]
  exact sum_congr rfl (fun p _ => (log_pow ..).symm)

lemma valuation_le {n : ℕ} (hn : 0 < n) (p : Prime) : valuation n p ≤ log n := by
  have a : p.val^((middle n).factorization p.val) ≤ n := Nat.pow_factorization_choose_le hn
  have b : (p.val:ℝ)^((middle n).factorization p.val) ≤ n := by exact_mod_cast a
  simpa only [valuation,loc,log_pow] using log_le_log (pow_pos (ppos p) _) b

lemma valuation_parity {n : ℕ} (hn : 0 < n) (p : Prime) (big : n < p.val^2) :
    (middle n).factorization p.val ≤ (n/p.val)%2 := by
  have h := Nat.div_le_self n 2
  have b := Nat.multiplicity_choose_aux (b := 2) p.property h
  rw [middle,Nat.factorization_choose p.property h (Nat.log_lt_of_lt_pow hn.ne' big)]
  have eq : Finset.Ico (1:ℕ) 2 = {1} := by decide
  rw [eq,sum_singleton,sum_singleton,sum_singleton,pow_one] at b
  rw [eq]
  have c : (n/2)/p.val ≤ (n-n/2)/p.val := Nat.div_le_div_right (by omega)
  have f : (n/2)/p.val = (n/p.val)/2 := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]
  omega

#print axioms middle_lower
#print axioms middle_sum
#print axioms valuation_le
#print axioms valuation_parity
end OrbArithmetic.Sharp
