import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Necessary exponent for one common trim on many cells

This calculation concerns only the two numerical requirements used by
the band constructor, with at least M² trimmed cells. It places no
restriction on other constructions of regular bands.
-/
namespace FieldTarget.OrbitTrim

set_option maxRecDepth 8192

/-- A common trim whose cost is 2Nδ, with sampling mass t^E and
physical mass t^(AJ), requires strict separation of the exponents. -/
theorem necessary {t A J E N : ℕ} {δ : ℝ} (ht : 2 ≤ t)
    (hN : (t^E)^2 ≤ N)
    (hbuffer : 1 / (((t^A)^J : ℕ) : ℝ)^100 < δ * (1 / (t : ℝ)))
    (hloss : (N : ℝ) * (2*δ) ≤ 1 / ((t^E : ℕ) : ℝ)^3) :
    E*5 + 1 < A*J*100 := by
  have ht1 : 1 < (t : ℝ) := by exact_mod_cast (show 1 < t from ht)
  have ht0 := zero_lt_one.trans ht1
  have hM : 0 < ((t^E : ℕ) : ℝ) := by positivity
  have hN' : ((t^E : ℕ) : ℝ)^2 ≤ N := by exact_mod_cast hN
  by_contra! hc
  have hpow : (((t^A)^J : ℕ) : ℝ)^100 ≤ ((t^E : ℕ) : ℝ)^5 * t := by
    rw [← pow_mul t A J, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ ht1.le hc
  have hsmall := (one_div_le_one_div_of_le (by positivity) hpow).trans_lt hbuffer
  rw [← one_div_mul_one_div] at hsmall
  have hδ := (mul_lt_mul_iff_left₀ (show 0 < 1 / (t : ℝ) by positivity)).mp hsmall
  have hd := lt_trans (by positivity : 0 < 1 / ((t^E : ℕ) : ℝ)^5) hδ
  apply hloss.not_gt
  calc
    _ = ((t^E : ℕ) : ℝ)^2 * (1 / ((t^E : ℕ) : ℝ)^5) := by field_simp
    _ < ((t^E : ℕ) : ℝ)^2 * (2 * δ) :=
      mul_lt_mul_of_pos_left (by linarith only [hd,hδ]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hN' (by positivity)

/-- At dilation multiplier five and above, the indicated count and
buffer/loss method cannot reach either of the first two physical powers. -/
theorem threshold {t A J E N : ℕ} {δ : ℝ} (ht : 2 ≤ t) (ha : 5 ≤ A)
    (he : E = A*(J+50)-50) (hN : (t^E)^2 ≤ N)
    (hbuffer : 1 / (((t^A)^J : ℕ) : ℝ)^100 < δ * (1 / (t : ℝ)))
    (hloss : (N : ℝ) * (2*δ) ≤ 1 / ((t^E : ℕ) : ℝ)^3) :
    3 ≤ J := by
  have h := necessary ht hN hbuffer hloss
  rw [Nat.mul_add] at he
  by_contra! hJ
  have := Nat.mul_le_mul_left A (show J ≤ 2 by omega)
  omega

end FieldTarget.OrbitTrim

#print axioms FieldTarget.OrbitTrim.necessary
#print axioms FieldTarget.OrbitTrim.threshold
