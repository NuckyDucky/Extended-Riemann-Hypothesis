import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Initial real-parameter tail estimate for the Mellin kernel of equation (89).
For t ≥ 1 and σ ≥ 0 the Mellin factor is at most one, so the
existing coefficient majorant can dominate every retained prime-power term.
The incomplete-gamma integral substitution and infinite-sum interchange
are separate analytic targets, not assumed to have been proved here. -/
noncomputable section
namespace SuperZeta.Voros
open scoped BigOperators

def primeKernel (sigma t : ℝ) (n : ℕ) : ℝ :=
  t ^ (-2*sigma) * (n:ℝ) ^ (-(1/2+t))

theorem primeKernel_bound {sigma t : ℝ} (hs : 0 ≤ sigma) (ht : 1 ≤ t) (n : ℕ) :
    primeKernel sigma t n ≤ (n:ℝ)^(-(1/2+t)) := by
  unfold primeKernel
  have h : t ^ (-2*sigma) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have hnon : 0 ≤ (n:ℝ)^(-(1/2+t)) := Real.rpow_nonneg (by positivity) _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h hnon

theorem weighted_tail_bound {sigma t d : ℝ} (hs : 0 ≤ sigma) (ht : 1 ≤ t)
    (hd : 0 ≤ d) (S : Finset ℕ) (a b : ℕ → ℝ)
    (hb : ∀ n ∈ S, 0 ≤ b n) (hab : ∀ n ∈ S, |a n| ≤ d*b n) :
    |∑ n ∈ S, a n * primeKernel sigma t n| ≤
      ∑ n ∈ S, d*b n * (n:ℝ)^(-(1/2+t)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  have hnon : 0 ≤ primeKernel sigma t n := by
    unfold primeKernel
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by positivity) _)
  rw [abs_mul, abs_of_nonneg hnon]
  exact (mul_le_mul_of_nonneg_right (hab n hn) hnon).trans
    (mul_le_mul_of_nonneg_left (primeKernel_bound hs ht n) (mul_nonneg hd (hb n hn)))

end SuperZeta.Voros
#print axioms SuperZeta.Voros.primeKernel_bound
#print axioms SuperZeta.Voros.weighted_tail_bound
