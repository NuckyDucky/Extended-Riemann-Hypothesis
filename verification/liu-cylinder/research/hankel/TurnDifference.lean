import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
Take one full turn between samples. At order one the weights compare
two consecutive stretches after dividing the longer stretch by eight.
Higher orders remove further powers of the level.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnDifference
open Finset

def read (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun n => f (8*n) - f n
  | d+1 => fun n => read f d n - read f d (8*n) / 8^(d+1)

def gain (z : ℂ) : ℕ → ℂ
  | 0 => z - 1
  | d+1 => (1 - z / 8^(d+1)) * gain z d

theorem one (f : ℕ → ℂ) (n : ℕ) :
    read f 1 n = (f (8*n) - f n) - (f (64*n) - f (8*n))/8 := by
  simp only [read,←mul_assoc]
  norm_num

theorem add (f g : ℕ → ℂ) (d n : ℕ) :
    read (fun m => f m + g m) d n = read f d n + read g d n := by
  induction d generalizing n with
  | zero => simp only [read];ring
  | succ d ih => simp only [read,ih];ring

theorem mode (f : ℕ → ℂ) (z : ℂ) (h : ∀ m, f (8*m) = z * f m) (d n : ℕ) :
    read f d n = gain z d * f n := by
  induction d generalizing n with
  | zero => simp only [read,h,gain];ring
  | succ d ih => simp only [read,ih,h,gain];ring

theorem gain_zero {j d : ℕ} (hj : j ≤ d) : gain ((8:ℂ)^j) d = 0 := by
  induction d with
  | zero =>
    have : j = 0 := by omega
    simp [this,gain]
  | succ d ih =>
    rcases eq_or_lt_of_le hj with he|hl
    · rw [he,gain,div_self (by norm_num : (8:ℂ)^(d+1) ≠ 0),sub_self,zero_mul]
    · rw [gain,ih (by omega),mul_zero]

theorem power (a : ℂ) {j d : ℕ} (hj : j ≤ d) (n : ℕ) :
    read (fun m => a * (m:ℂ)^j) d n = 0 := by
  rw [mode _ ((8:ℂ)^j) (by intro m;push_cast;rw [mul_pow];ring),gain_zero hj,zero_mul]

theorem forget_polynomial (f : ℕ → ℂ) (a : ℕ → ℂ) (d n : ℕ) :
    read (fun m => f m + ∑ j ∈ range (d+1), a j * (m:ℂ)^j) d n = read f d n := by
  have aux (k : ℕ) (hk : k ≤ d+1) (x : ℕ) :
      read (fun m => ∑ j ∈ range k, a j * (m:ℂ)^j) d x = 0 := by
    induction k with
    | zero => simpa using power 0 (Nat.zero_le d) x
    | succ k ih =>
      simp only [sum_range_succ]
      rw [add,ih (by omega),power _ (by omega),add_zero]
  rw [add,aux _ le_rfl,add_zero]

/-- All orders retain at least six sevenths of the first-order amplitude
throughout the closed disk of radius eight. -/
theorem lower_aux (z : ℂ) (hz : ‖z‖ ≤ 8) (k : ℕ) :
    (6 + (1/8:ℝ)^k) * ‖gain z 1‖ ≤ 7 * ‖gain z (k+1)‖ := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let x := (1/8:ℝ)^k
    have hx : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp : 0 ≤ x := by unfold x;positivity
    have hstep : 1 - x/8 ≤ ‖1 - z / 8^(k+1+1)‖ := by
      have hh : ‖z / 8^(k+1+1)‖ ≤ x/8 := by
        rw [norm_div,norm_pow]
        norm_num
        unfold x
        rw [div_pow,one_pow,pow_succ,pow_succ]
        field_simp
        linarith
      have ht := norm_sub_norm_le (1:ℂ) (z / 8^(k+1+1))
      rw [norm_one] at ht
      linarith
    conv_rhs => rw [gain,norm_mul]
    rw [pow_succ]
    change (6 + x*(1/8)) * _ ≤ _
    have hstep' : 0 ≤ 1-x/8 := by linarith
    calc
      _ ≤ ((1-x/8)*(6+x))*‖gain z 1‖ := by
        gcongr
        nlinarith [mul_nonneg hp (sub_nonneg.mpr hx)]
      _ = (1-x/8)*((6+x)*‖gain z 1‖) := by ring
      _ ≤ (1-x/8)*(7*‖gain z (k+1)‖) := mul_le_mul_of_nonneg_left ih hstep'
      _ ≤ ‖1 - z / 8^(k+1+1)‖*(7*‖gain z (k+1)‖) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = _ := by ring

theorem uniform_gain (z : ℂ) (hl : 1 < ‖z‖) (hu : ‖z‖ < 8) :
    0 < (6/7:ℝ) * ‖gain z 1‖ ∧
    ∀ d : ℕ, 1 ≤ d → (6/7:ℝ) * ‖gain z 1‖ ≤ ‖gain z d‖ := by
  constructor
  · have h₁ : z ≠ 1 := by intro he;rw [he,norm_one] at hl;linarith
    have h₈ : 1 - z / 8 ≠ 0 := by
      intro he
      have he' : z = 8 := by linear_combination -8 * he
      rw [he'] at hu
      norm_num at hu
    simp only [gain,Nat.zero_add,pow_one,norm_mul]
    exact mul_pos (by norm_num) (mul_pos (norm_pos_iff.mpr h₈)
      (norm_pos_iff.mpr (sub_ne_zero.mpr h₁)))
  · rintro (_|k) hk
    · omega
    have hh := lower_aux z hu.le k
    nlinarith [show 0 ≤ (1/8:ℝ)^k * ‖gain z 1‖ by positivity]

#print axioms one
#print axioms mode
#print axioms forget_polynomial
#print axioms uniform_gain
end FieldTarget.CylinderThesis.TurnDifference
