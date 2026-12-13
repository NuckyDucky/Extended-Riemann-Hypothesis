import FiniteGridLimit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An integer certificate for the sampling index

Only natural-number inequalities appear in the certificate. A valid
certificate gives an upper bound on the least stage and a sufficient
sample index in its own right. No real exponential has to be evaluated.
-/
namespace FieldTarget.FiniteGrid.Dyadic
open Prefix (rate)

def charge (j : ℕ) :=
  (j+1) * ((j+1)^2 * (j+1)^2 * 3)^(j+1)

def high (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), charge j * k^j

def Valid (k l : ℕ) : Prop :=
  k+8 ≤ 2^l ∧ l*(k+1) ≤ 2^l ∧ 2^(k+1) * high k < 2^l

instance (k l : ℕ) : Decidable (Valid k l) := by unfold Valid; infer_instance

theorem budget_le (j : ℕ) : budget j ≤ (charge j : ℝ) := by
  let m := j+1
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have he : Real.exp (2 * Real.log ((m:ℝ)^2) + 1) ≤
      (m:ℝ)^2 * (m:ℝ)^2 * 3 := by
    rw [two_mul,Real.exp_add,Real.exp_add,Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by positivity)
  unfold budget entry height charge
  rw [Real.exp_nat_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he m) hm.le

theorem discount {k l j : ℕ} (h : l*(k+1) ≤ 2^l) (hj : j ≤ k) :
    error j (2^l) ≤ 2 / (2:ℝ)^l := by
  have ho : l*(j+1) ≤ 2^l := (Nat.mul_le_mul_left l (Nat.succ_le_succ hj)).trans h
  have hp : ((2:ℝ)^l)^(j+1) ≤ 2^(2^l:ℕ) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ho
  have hb : ((2:ℝ)^l)^j * (1/2)^(2^l:ℕ) ≤ ((2:ℝ)^l)⁻¹ := by
    rw [one_div,inv_pow,← div_eq_mul_inv,← one_div ((2:ℝ)^l),
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ]
    exact hp
  rw [error,rate,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv (2:ℝ)]
  linarith

theorem sufficient {k l : ℕ} (h : Valid k l) : loss k (2^l) < rate k := by
  have hh : (2:ℝ)^(k+1) * high k < 2^l := by exact_mod_cast h.2.2
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (charge j : ℝ) * (2 / (2:ℝ)^l) * (k:ℝ)^j := by
      refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul (budget_le j) (discount h.2.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (error_nonneg _ _) (by positivity)
    _ = (high k : ℝ) * (2 / (2:ℝ)^l) := by
      simp only [high,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ < _ := by
      rw [rate,one_div,inv_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),
        inv_mul_eq_div,lt_div_iff₀ (by positivity)]
      rw [pow_succ] at hh
      linarith

theorem stage_le {k l : ℕ} (h : Valid k l) : stage k ≤ 2^l := by
  classical
  exact Nat.find_min' (exists_stage k) ⟨h.1,sufficient h⟩

theorem examples : Valid 0 3 ∧ Valid 1 15 ∧ Valid 2 31 ∧ Valid 3 50 ∧ Valid 4 70 ∧
    Valid 5 92 ∧ Valid 6 116 ∧ Valid 7 140 ∧ Valid 8 165 := by decide +kernel

theorem cubic : stage 3 ≤ 2^50 :=
  stage_le (k := 3) (l := 50) examples.2.2.2.1

end FieldTarget.FiniteGrid.Dyadic

#print axioms FieldTarget.FiniteGrid.Dyadic.budget_le
#print axioms FieldTarget.FiniteGrid.Dyadic.discount
#print axioms FieldTarget.FiniteGrid.Dyadic.sufficient
#print axioms FieldTarget.FiniteGrid.Dyadic.stage_le
#print axioms FieldTarget.FiniteGrid.Dyadic.examples
#print axioms FieldTarget.FiniteGrid.Dyadic.cubic
