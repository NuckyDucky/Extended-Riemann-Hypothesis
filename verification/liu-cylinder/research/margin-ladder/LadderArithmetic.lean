import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
# The fixed-scale ladder: admissible exponents and the two thresholds

Private research file, 23 December 2026. It imports OpenAI's scale
parameters (for the exponent bound) and Mathlib, and nothing else.

* `vacuous`: every statement of the form `∀ P : ScaleParams, P.J = J → Φ P`
  holds when `J < 100000`. `MarginGuard`, `RowCheck`, `AreaGuard` and
  `Guard` all have this form.
* `forward_exponent`: with `X = b^(2J+100)` and `m = b^J`, a zero on the
  line `Re = cutoff J` contributes `X^(β-1) = b/m` exactly.
* `reverse_exponent`: the loss `X^(β-1) b^(2(1-β))` in the averaging
  argument is a smaller power of `b` than the margin `b/m` exactly when
  `β < reverseCut J = 1/2 + 25/(J+49)`.
* `gap`: for `J ≥ 2`, `0 < cutoff J - reverseCut J < 1/(2J)`.
* `strip_iff`: `cutoff J < 1 ↔ 2 ≤ J`.
-/

namespace LadderArithmetic
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

theorem no_small_exponent (P : ScaleParams) : 100000 ≤ P.J := P.J_large

theorem vacuous {J : ℕ} (hJ : J < 100000) (Φ : ScaleParams → Prop) :
    ∀ P : ScaleParams, P.J = J → Φ P := by
  intro P hP
  exact absurd P.J_large (by omega)

/-- The same formula as `GreenGrid.cutoff`. -/
noncomputable def cutoff (J : ℕ) : ℝ := 1/2 + 51/(2*(J:ℝ)+100)

/-- The threshold below which a zero-free strip gives the margin guard. -/
noncomputable def reverseCut (J : ℕ) : ℝ := 1/2 + 25/((J:ℝ)+49)

theorem first_rung : cutoff 100000 = 1/2 + 51/200100 := by
  unfold cutoff; norm_num

theorem first_rung_reverse : reverseCut 100000 = 1/2 + 25/100049 := by
  unfold reverseCut; norm_num

theorem forward_exponent (J : ℕ) : (2*(J:ℝ)+100) * (cutoff J - 1) = 1 - J := by
  unfold cutoff
  have h : (2*(J:ℝ)+100) ≠ 0 := by positivity
  field_simp
  ring

theorem reverse_exponent (J : ℕ) (β : ℝ) :
    (2*(J:ℝ)+100) * (β - 1) + 2*(1 - β) < 1 - J ↔ β < reverseCut J := by
  unfold reverseCut
  have h : (0:ℝ) < (J:ℝ) + 49 := by positivity
  have e : (1:ℝ)/2 + 25/((J:ℝ)+49) = ((J:ℝ)+99) / (2*((J:ℝ)+49)) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith

theorem gap_eq (J : ℕ) :
    cutoff J - reverseCut J = ((J:ℝ) - 1) / ((2*(J:ℝ)+100)*((J:ℝ)+49)) := by
  unfold cutoff reverseCut
  have h₁ : (2*(J:ℝ)+100) ≠ 0 := by positivity
  have h₂ : ((J:ℝ)+49) ≠ 0 := by positivity
  field_simp
  ring

theorem gap (J : ℕ) (hJ : 2 ≤ J) :
    0 < cutoff J - reverseCut J ∧ cutoff J - reverseCut J < 1/(2*(J:ℝ)) := by
  rw [gap_eq]
  have hJ' : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hd : 0 < (2*(J:ℝ)+100)*((J:ℝ)+49) := by positivity
  constructor
  · exact div_pos (by linarith) hd
  · rw [div_lt_div_iff₀ hd (by positivity)]
    nlinarith

theorem strip_iff (J : ℕ) : cutoff J < 1 ↔ 2 ≤ J := by
  unfold cutoff
  have hd : (0:ℝ) < 2*(J:ℝ)+100 := by positivity
  constructor
  · intro h
    have h₁ : (51:ℝ)/(2*(J:ℝ)+100) < 1/2 := by linarith
    rw [div_lt_div_iff₀ hd (by norm_num)] at h₁
    have h₂ : (1:ℝ) < J := by linarith
    have h₃ : 1 < J := by exact_mod_cast h₂
    omega
  · intro h
    have hJ : (2:ℝ) ≤ J := by exact_mod_cast h
    have h₁ : (51:ℝ)/(2*(J:ℝ)+100) < 1/2 := by
      rw [div_lt_div_iff₀ hd (by norm_num)]
      linarith
    linarith

#print axioms no_small_exponent
#print axioms vacuous
#print axioms first_rung
#print axioms first_rung_reverse
#print axioms forward_exponent
#print axioms reverse_exponent
#print axioms gap_eq
#print axioms gap
#print axioms strip_iff
end LadderArithmetic
