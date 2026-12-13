import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform exponential tail estimate

On the terms indexed by i ≥ N we may insert exp(i − N). This turns
the tail bound into a full exponential with a larger argument.
-/

namespace FieldTarget.AxisGaussian
open Filter Real Finset
open scoped Topology

theorem tail (z : ℝ) (N : ℕ) :
    |exp z - ∑ i ∈ range N, z ^ i / i.factorial| ≤ exp (exp 1 * |z| - N) := by
  have hs : HasSum (fun i : ℕ => z ^ i / i.factorial) (exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have ht := (hs.tendsto_sum_nat.sub_const (∑ i ∈ range N, z ^ i / i.factorial)).abs
  rw [exp_sub, le_div_iff₀' (exp_pos _)]
  apply le_of_tendsto (ht.const_mul _)
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [← sum_Ico_eq_sub _ hk]
  calc
    _ ≤ exp N * ∑ i ∈ Ico N k, |z ^ i / (i.factorial : ℝ)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (exp_pos _).le
    _ ≤ ∑ i ∈ Ico N k, (exp 1 * |z|) ^ i / i.factorial := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h : exp N ≤ exp 1 ^ i := by
        rw [← exp_nat_mul, mul_one, exp_le_exp]
        exact_mod_cast (mem_Ico.mp hi).1
      rw [abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ ∑ i ∈ range k, (exp 1 * |z|) ^ i / i.factorial :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2) (fun _ _ _ => by positivity)
    _ ≤ exp (exp 1 * |z|) := sum_le_exp_of_nonneg (by positivity) k

end FieldTarget.AxisGaussian

#print axioms FieldTarget.AxisGaussian.tail
