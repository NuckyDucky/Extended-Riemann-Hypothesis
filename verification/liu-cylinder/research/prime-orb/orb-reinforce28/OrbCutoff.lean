module
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! ## Integer obstruction to the continuous endpoint -/
@[expose] public section
noncomputable section
namespace PrimeOrb.Cutoff
open Real

theorem log_square {m : ℕ} (hm : 1 < m) (t : ℕ) :
    (log (m:ℝ))^2 ≠ t := by
  have hr : 1 < (m:ℝ) := by exact_mod_cast hm
  have eq : Complex.log (m:ℂ) = ((log (m:ℝ)):ℂ) := by
    rw [Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  have nz : Complex.log (m:ℂ) ≠ 0 := by
    rw [eq,Complex.ofReal_ne_zero]
    exact (log_pos hr).ne'
  have tr := Complex.transcendental_log nz (isAlgebraic_natCast m)
  intro e
  apply Transcendental.pow tr (show 0 < (2:ℕ) by decide)
  rw [eq,← Complex.ofReal_pow,e,Complex.ofReal_natCast]
  exact isAlgebraic_natCast _

theorem strict {m J r : ℕ} {c : ℝ} (hm : 1 < m) (hc : 0 < c)
    (lo : c * log m ≤ r) (hi : c * r * J ≤ 2 * log m) :
    c^2 * J < 2 := by
  have p := log_pos (show 1 < (m:ℝ) by exact_mod_cast hm)
  have j0 : (0:ℝ) ≤ J := by positivity
  have weak : c^2 * J ≤ 2 := by
    apply (mul_le_mul_iff_left₀ p).mp
    calc
      _ = c * (c * log m) * J := by ring
      _ ≤ c * r * J := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo hc.le) j0
      _ ≤ _ := hi
  apply weak.lt_of_ne
  intro e
  have j : 0 < (J:ℝ) := j0.lt_of_ne fun he => by rw [← he,mul_zero] at e; norm_num at e
  have req : (r:ℝ) = c * log m := by
    refine le_antisymm ?_ lo
    apply (mul_le_mul_iff_right₀ hc).mp
    apply (mul_le_mul_iff_left₀ j).mp
    exact hi.trans_eq (by linear_combination -(log m)*e)
  apply log_square (m:=m^2) (one_lt_pow₀ hm (by decide)) (2*J*r^2)
  rw [Nat.cast_pow,log_pow]
  push_cast
  rw [req]
  linear_combination -2*(log m)^2*e

theorem rounding {c x : ℝ} {J : ℕ} (hc : 0 < c)
    (hx : 0 ≤ x) (room : c ≤ (2 - c^2 * J) * x) :
    c * (⌈c * (J * x)⌉₊:ℝ) ≤ 2*x := by
  have up := Nat.ceil_lt_add_one (show 0 ≤ c * ((J:ℝ) * x) by positivity)
  linear_combination room + c * up.le

#print axioms log_square
#print axioms strict
#print axioms rounding
end PrimeOrb.Cutoff
