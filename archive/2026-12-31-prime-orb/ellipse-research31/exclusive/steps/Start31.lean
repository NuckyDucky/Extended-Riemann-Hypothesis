import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Geometric inversion for real arithmetic functions with a known first term. -/

noncomputable section
namespace E31.Exclusive
open ArithmeticFunction Finset

structure Starts (f : ArithmeticFunction ℝ) (a : ℕ) : Prop where
  nonnegative : ∀ n, 0 ≤ f n
  lower : ∀ n, n < a → f n = 0
  endpoint : f a = 1

theorem Starts.mul {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : Starts f a) (hg : Starts g b) (ha : 0 < a) (hb : 0 < b) :
    Starts (f*g) (a*b) := by
  constructor
  · intro n
    rw [ArithmeticFunction.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (hf.nonnegative _) (hg.nonnegative _)
  · intro n hn
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero ?_
    rintro ⟨d,e⟩ h
    have he : d*e = n := (Nat.mem_divisorsAntidiagonal.mp h).1
    change f d * g e = 0
    by_cases h₁ : d < a
    · rw [hf.lower d h₁,zero_mul]
    by_cases h₂ : e < b
    · rw [hg.lower e h₂,mul_zero]
    exact (hn.not_ge (he ▸ Nat.mul_le_mul (le_of_not_gt h₁) (le_of_not_gt h₂))).elim
  · rw [ArithmeticFunction.mul_apply]
    rw [sum_eq_single_of_mem (a,b) (Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl,mul_ne_zero ha.ne' hb.ne'⟩)]
    · exact (show f a * g b = 1 by rw [hf.endpoint,hg.endpoint,one_mul])
    rintro ⟨d,e⟩ h hne
    have he : d*e = a*b := (Nat.mem_divisorsAntidiagonal.mp h).1
    change f d * g e = 0
    by_cases h₁ : d < a
    · rw [hf.lower d h₁,zero_mul]
    by_cases h₂ : e < b
    · rw [hg.lower e h₂,mul_zero]
    have hd : d = a := by
      by_contra hne'
      have hl := Nat.mul_lt_mul_of_pos_right (show a < d by omega) hb
      have hu := Nat.mul_le_mul_left d (show b ≤ e by omega)
      omega
    subst d
    exact (hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha he))).elim


namespace General
variable (U Y : ArithmeticFunction ℝ)

def stage : ℕ → ArithmeticFunction ℝ
  | 0 => Y
  | r+1 => Y - U * stage r

variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}

theorem stage_error (h : Y - P = U * P) (r : ℕ) :
    stage U Y r - P = (-1) ^ r * (U ^ (r+1) * P) := by
  induction r with
  | zero => simpa only [stage, pow_zero, one_mul, zero_add, pow_one] using h
  | succ r ih =>
    rw [stage]
    calc
      _ = -(U * (stage U Y r - P)) := by rw [mul_sub]; linear_combination h
      _ = _ := by rw [ih, pow_succ (-1 : ArithmeticFunction ℝ) r, pow_succ U (r+1)]; ring

theorem remainder_starts (hu : Starts U a) (hp : Starts P b) (ha : 0 < a)
    (hb : 0 < b) (r : ℕ) : Starts (U^(r+1)*P) (b*a^(r+1)) := by
  induction r with
  | zero => rw [zero_add,pow_one,pow_one,Nat.mul_comm]; exact hu.mul hp ha hb
  | succ r ih =>
    rw [pow_succ' U (r+1),mul_assoc, pow_succ' a (r+1), mul_left_comm b]
    exact hu.mul ih ha (by positivity)

theorem error_at (h : Y-P=U*P) (r n : ℕ) :
    stage U Y r n - P n = (-1:ℝ)^r * (U^(r+1)*P) n := by
  change (stage U Y r - P) n = _
  rcases Nat.even_or_odd r with hr|hr
  · have e : (-1 : ArithmeticFunction ℝ)^r = 1 := hr.neg_one_pow (α := ArithmeticFunction ℝ)
    rw [stage_error h,e,one_mul,hr.neg_one_pow,one_mul]
  · have e : (-1 : ArithmeticFunction ℝ)^r = -1 := hr.neg_one_pow (α := ArithmeticFunction ℝ)
    have q : (-1 : ArithmeticFunction ℝ) * (U^(r+1)*P) = -(U^(r+1)*P) := by ring
    rw [stage_error h,e,q,hr.neg_one_pow,neg_one_mul]
    rfl

theorem stage_exact (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) {r n : ℕ} (hn : n < b*a^(r+1)) :
    stage U Y r n = P n := by
  rw [← sub_eq_zero, error_at h, (remainder_starts hu hp ha hb r).lower n hn, mul_zero]

theorem stage_sharp (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    stage U Y r (b*a^(r+1)) - P (b*a^(r+1)) = (-1:ℝ)^r := by
  rw [error_at h, (remainder_starts hu hp ha hb r).endpoint, mul_one]

theorem stage_upper (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) {r : ℕ} (hr : Even r) (n : ℕ) :
    P n ≤ stage U Y r n := by
  rw [← sub_nonneg, error_at h, hr.neg_one_pow, one_mul]
  exact (remainder_starts hu hp ha hb r).nonnegative n

theorem stage_lower (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) {r : ℕ} (hr : Odd r) (n : ℕ) :
    stage U Y r n ≤ P n := by
  rw [← sub_nonpos, error_at h, hr.neg_one_pow, neg_one_mul]
  exact neg_nonpos.mpr ((remainder_starts hu hp ha hb r).nonnegative n)

#print axioms Starts.mul
#print axioms stage_error
#print axioms remainder_starts
#print axioms error_at
#print axioms stage_exact
#print axioms stage_sharp
#print axioms stage_upper
#print axioms stage_lower
end General
end E31.Exclusive

