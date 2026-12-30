import WidthBack
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! ## Exact fee obtained by refining a geometric subdivision -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical



/-- A relative increment costs at most `P` times its size.
The last endpoint need only reach the zero profile. -/
theorem subdivide {a b P R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < P)
    (v : (x : ℝ) → 0 < x → ℝ)
    (stop : ∀ x (hx : 0 < x), b ≤ x → v x hx ≤ R)
    (step : ∀ x (hx : 0 < x) c (hc : 1 ≤ c),
      v x hx ≤ v (x*c) (mul_pos hx (zero_lt_one.trans_le hc)) + P * (c-1)) :
    v a ha ≤ R + P * (log b-log a) := by
  have hb := ha.trans_le hab
  apply le_of_forall_pos_le_add
  intro ε hε
  let w := log b - log a + ε/P
  have hw : 0 < w :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (log_le_log ha hab)) (div_pos hε hp)
  have hlast : b/a < exp w := by
    rw [← log_lt_log_iff (div_pos hb ha) (exp_pos _), log_div hb.ne' ha.ne',log_exp]
    exact lt_add_of_pos_right _ (div_pos hε hp)
  obtain ⟨n,hn,hend⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_one_add_div_pow_exp w).eventually (lt_mem_nhds hlast))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let c := 1 + w/n
  have hc : 1 ≤ c := le_add_of_nonneg_right (div_pos hw hn').le
  have hc' := zero_lt_one.trans_le hc
  have hx (j : ℕ) := mul_pos ha (pow_pos hc' j)
  have iter (j : ℕ) :
      v a ha ≤ v (a*c^j) (hx j) + j * (P * (c-1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have next := step _ (hx j) c hc
      simp only [pow_succ, ← mul_assoc a, Nat.cast_succ]
      linarith only [ih,next]
  have reach : b ≤ a*c^n := by
    rw [mul_comm a]
    exact ((div_lt_iff₀ ha).mp hend).le
  have fee : (n:ℝ) * (P * (c-1)) = P * (log b-log a) + ε := by
    unfold c w
    field_simp
    ring
  linarith only [fee,iter n,stop _ (hx n) reach]

#print axioms subdivide
end OrbArithmetic.Width
