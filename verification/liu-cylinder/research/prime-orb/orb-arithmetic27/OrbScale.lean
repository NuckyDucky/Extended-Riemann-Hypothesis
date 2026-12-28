import OrbAnswer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic

/-! The interval is paid for at the actual arithmetic height.
Height comparison follows the local CylinderCeiling and OpenAI math
Activation/Theorem.lean, 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. -/
noncomputable section
namespace OrbArithmetic
open Real Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}

theorem height_range (s : Scale Q.q sa) (C : ℕ) :
    0 ≤ High.height s (Module.finrank ℚ K) C ∧
    High.height s (Module.finrank ℚ K) C ≤ (Q.c + C) * s.m := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  change 0 ≤ s.m * Q.c + C * √(log s.m) ∧ s.m * Q.c + C * _ ≤ (Q.c + C) * s.m
  constructor
  · have := Q.c_pos
    positivity
  · rw [add_mul, mul_comm (s.m : ℝ)]
    gcongr
    exact (Real.sqrt_le_sqrt (Real.log_le_self (by linarith))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hm))

/-- Number of nodes allowed. No sparsity or uniform distribution of the output is needed. -/
def nodes (K : Type) [Field K] [NumberField K] (h : ℝ) : ℝ := Nat.card (WidthBox K h)

theorem nodes_one (K : Type) [Field K] [NumberField K] (h : ℝ) : 1 ≤ nodes K h := by
  unfold nodes
  exact_mod_cast (Nat.card_pos (α := WidthBox K h))

theorem capacity (Q : DigitPrime K) (sa : ScaleParams) (C k : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa,
      let h := height s (Module.finrank ℚ K) C
      h + 2*(log (nodes K h) + 2*(s.m:ℝ)^(k+1)) <
        (radius sa).inner * (s.m:ℝ)^(k+1+1) / Module.finrank ℚ K := by
  let d : ℝ := Module.finrank ℚ K
  let A : ℝ := (1+2*d)*(Q.c+C) + 2*d*log 3 + 4
  have hd : 0 < d := by unfold d; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hr := (radius sa).inner_pos
  filter_upwards [(Scale.tendsto_m_real.const_mul_atTop hr).eventually
    (eventually_gt_atTop (A*d))] with s hs
  let h := height s (Module.finrank ℚ K) C
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hmk : (s.m:ℝ) ≤ (s.m:ℝ)^(k+1) := le_self_pow₀ hm (Nat.succ_ne_zero _)
  obtain ⟨h₀,h₁⟩ := height_range (Q := Q) s C
  have hw : h ≤ (Q.c+C)*(s.m:ℝ)^(k+1) :=
    h₁.trans (mul_le_mul_of_nonneg_left hmk (by have := Q.c_pos; positivity))
  have hn : log (nodes K h) ≤ d*(h+log 3) := log_card_widthBox_le K h₀
  have hl : 0 ≤ 2*d*log 3 := by have := log_pos (by norm_num : (1:ℝ) < 3); positivity
  calc
    h + 2*(log (nodes K h) + 2*(s.m:ℝ)^(k+1)) ≤ A * (s.m:ℝ)^(k+1) := by
      unfold A
      linarith only [hn,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1+2*d),
        mul_le_mul_of_nonneg_left (hm.trans hmk) hl]
    _ < (radius sa).inner * (s.m:ℝ)^(k+1+1) / d := by
      have hs' : A*d < (radius sa).inner * s.m := hs
      rw [lt_div_iff₀ hd,pow_succ _ (k+1)]
      linarith only [mul_lt_mul_of_pos_right hs' (by positivity : 0 < (s.m:ℝ)^(k+1))]

#print axioms capacity
end OrbArithmetic
