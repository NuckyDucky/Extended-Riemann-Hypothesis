import ArcBand
import Mathlib.Data.Nat.Choose.Factorization

/-! ## An elementary finite bound for all the prime contributions -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

private lemma log_factorial {n : ℕ} :
    ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * log p ≤
      n*log n := by
  have h : (n.factorial:ℝ) =
      ∏ p ∈ n.factorial.primeFactors, (p:ℝ) ^ (n.factorial.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  have nz (p : ℕ) (hp : p ∈ n.factorial.primeFactors) :
      (p:ℝ)^(n.factorial.factorization p) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hle := log_le_log (by exact_mod_cast n.factorial_pos : 0 < (n.factorial:ℝ))
    (by exact_mod_cast n.factorial_le_pow : (n.factorial:ℝ) ≤ (n:ℝ)^n)
  rw [h,log_prod nz,log_pow] at hle
  simpa only [log_pow] using hle

private lemma share {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n:ℝ) * (log p / p) ≤ 2 * ((n.factorial.factorization p : ℝ) * log p) := by
  have l : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp
      (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa only [pow_one] using Finset.single_le_sum
      (f := fun j => n / p^j) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Finset.Ico 1 (Nat.log p n + 2) from Finset.mem_Ico.mpr (by omega))
  have ppos := hp.pos
  have count : 1 ≤ n / p := (Nat.le_div_iff_mul_le ppos).mpr (by simpa)
  have nle : n ≤ 2*n.factorial.factorization p*p := by
    have h₁ : n < (n/p+1)*p :=
      (Nat.div_lt_iff_lt_mul ppos).mp (Nat.lt_succ_self _)
    exact h₁.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hpr : 0 < (p:ℝ) := by exact_mod_cast ppos
  have hdiv : (n:ℝ)/p ≤ 2*(n.factorial.factorization p:ℝ) :=
    (div_le_iff₀ hpr).mpr (by exact_mod_cast nle)
  have logp := log_nonneg (by exact_mod_cast hp.one_lt.le : 1 ≤ (p:ℝ))
  calc
    _ = (n:ℝ)/p * log p := by ring
    _ ≤ _ := by rw [← mul_assoc 2]; exact mul_le_mul_of_nonneg_right hdiv logp

theorem prime_budget {U : ℝ} (hu : 1 ≤ U) (S : Finset Nat.Primes)
    (hs : ∀ p ∈ S, (p.val:ℝ) ≤ U) :
    ∑ p ∈ S, log p.val / p.val ≤ 2 * log U := by
  let n := ⌊U⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hu
  have hm : 0 < (n:ℝ) := by exact_mod_cast hn
  have sub : S.image Subtype.val ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨r.property,
      Nat.dvd_factorial r.property.pos (Nat.le_floor (hs r hr)),n.factorial_ne_zero⟩
  have le := (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => (n.factorial.factorization p:ℝ)*log p) sub
    (fun p hp _ => mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)))).trans
        (log_factorial (n:=n))
  have compare := (Finset.sum_image (s := S) (g := Subtype.val)
    (f := fun p : ℕ => (n.factorial.factorization p:ℝ)*log p)
    Nat.Primes.coe_nat_injective.injOn).symm.trans_le le
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2*((n.factorial.factorization p.val:ℝ)*log p.val) :=
      Finset.sum_le_sum fun p hp => share p.property (Nat.le_floor (hs p hp))
    _ ≤ 2*(n*log n) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left compare (by norm_num)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (log_le_log hm (Nat.floor_le (by linarith : 0 ≤ U))) (by norm_num)) hm.le

#print axioms prime_budget
end OrbArithmetic.Points
