import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

noncomputable section
namespace E31
open Finset ArithmeticFunction

/-- Quadratic Euler data with the four trace pairs and singular unit included. -/
structure CubeData where
  coeff : Bool → ArithmeticFunction ℝ
  invCoeff : Bool → ArithmeticFunction ℝ
  multiplicative : ∀ c, (coeff c).IsMultiplicative
  inv_multiplicative : ∀ c, (invCoeff c).IsMultiplicative
  inverse : ∀ c, invCoeff c * coeff c = 1
  inv_power : ∀ (c : Bool) {p : ℕ}, p.Prime → ∀ j : ℕ,
    invCoeff c (p^j) = match j with
      | 0 => 1
      | 1 => -coeff c p
      | 2 => coeff false p - 1
      | _+3 => 0
  recurrence : ∀ (c : Bool) {p : ℕ}, p.Prime → ∀ j : ℕ,
    coeff c (p^(j+2)) =
      coeff c p * coeff c (p^(j+1)) - (coeff false p - 1) * coeff c (p^j)
  prime_types : ∀ {p : ℕ}, p.Prime →
    (coeff false p = coeff true p ∧
      (coeff false p = 0 ∨ coeff false p = 1 ∨ coeff false p = 2)) ∨
    (coeff false p = 2 ∧ coeff true p = -1)

namespace CubeData
variable (D : CubeData)

theorem coeff_unit (c : Bool) : D.coeff c 1 = 1 := (D.multiplicative c).1

def localInv (c : Bool) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -D.coeff c p
  | 2 => D.coeff false p - 1
  | _ + 3 => 0

theorem inv_at_power (c : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    D.invCoeff c (p^j) = D.localInv c p j := by
  rw [D.inv_power c hp]
  match j with
  | 0 | 1 | 2 | _+3 => rfl

-- The summation argument from EllipseInverse.eval_pow is independent of the forms.
theorem eval_pow {p : ℕ} (hp : p.Prime) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    (f * g) (p^j) = ∑ i ∈ Finset.range (j+1), f (p^i) * g (p^(j-i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d k => f d * g k),Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd : p^j / p^i = p^(j-i) := by
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hij,pow_add]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos i)
  rw [hd]

def u : ArithmeticFunction ℝ := ⟨fun n => |D.invCoeff true n|, by simp⟩

theorem u_apply (n : ℕ) : D.u n = |D.invCoeff true n| := rfl

theorem u_nonneg (n : ℕ) : 0 ≤ D.u n := by rw [D.u_apply]; exact abs_nonneg _

theorem u_mul : D.u.IsMultiplicative := by
  constructor
  · rw [D.u_apply, (D.inv_multiplicative true).1, abs_one]
  · intro a b hab
    simp only [D.u_apply, (D.inv_multiplicative true).2 hab, abs_mul]

/-- Transfer any prime-power comparison with a nonnegative lower sequence. -/
theorem compare_powers {f g : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 ≤ f (p^j) ∧ f (p^j) ≤ g (p^j))
    (n : ℕ) : f n ≤ g n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [hf.multiplicative_factorization f hn, hg.multiplicative_factorization g hn]
  exact prod_le_prod₀ (fun p hp => (h p (Nat.prime_of_mem_primeFactors hp) _).1)
    (fun p hp => (h p (Nat.prime_of_mem_primeFactors hp) _).2)

variable {p : ℕ}

theorem split_mass (hp : p.Prime) (hm : D.coeff false p = 2) (j : ℕ) :
    D.coeff false (p^j) = (j:ℝ) + 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j, ih with
    | 0, _ => simp [D.coeff_unit]
    | 1, _ => norm_num [hm]
    | j+2, ih =>
      rw [D.recurrence false hp, ih (j+1) (by omega), ih j (by omega), hm]
      push_cast
      ring

theorem mass_power_nonneg (hp : p.Prime) (j : ℕ) :
    0 ≤ D.coeff false (p^j) := by
  by_cases hm : D.coeff false p = 2
  · rw [D.split_mass hp hm]; positivity
  have ht : D.coeff false p = 0 ∨ D.coeff false p = 1 := by
    rcases D.prime_types hp with ⟨_,h|h|h⟩ | ⟨h,_⟩ <;> simp_all
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j, ih with
    | 0, _ => simp [D.coeff_unit]
    | 1, _ => rcases ht with h|h <;> norm_num [h]
    | j+2, ih =>
      rw [D.recurrence false hp]
      rcases ht with h|h
      · simpa [h] using ih j (by omega)
      · simpa [h] using ih (j+1) (by omega)

theorem equal_powers (hp : p.Prime) (he : D.coeff false p = D.coeff true p) (j : ℕ) :
    D.coeff false (p^j) = D.coeff true (p^j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j, ih with
    | 0, _ => simp [D.coeff_unit]
    | 1, _ => simpa using he
    | j+2, ih =>
      rw [D.recurrence false hp, D.recurrence true hp, ih (j+1) (by omega), ih j (by omega), he]

theorem u_mass_power (hp : p.Prime) (j : ℕ) : D.u (p^j) ≤ D.coeff false (p^j) := by
  rw [D.u_apply, D.inv_at_power true hp]
  match j with
  | 0 => simp [localInv, D.coeff_unit]
  | 1 =>
    simp only [localInv, abs_neg, pow_one]
    rcases D.prime_types hp with ⟨he,h⟩ | ⟨hm,ha⟩
    · rw [← he, abs_of_nonneg (by simpa using D.mass_power_nonneg hp 1)]
    · norm_num [hm,ha]
  | 2 =>
    have h2 := D.recurrence false hp 0
    simp only [zero_add, pow_zero, pow_one, D.coeff_unit] at h2
    rw [h2]
    rcases D.prime_types hp with ⟨_,h|h|h⟩ | ⟨h,_⟩ <;> norm_num [localInv, h]
  | j+3 => simpa [localInv] using D.mass_power_nonneg hp (j+3)

theorem u_mass (n : ℕ) : D.u n ≤ D.coeff false n :=
  compare_powers D.u_mul (D.multiplicative false)
    (fun _ hp j => ⟨D.u_nonneg _, D.u_mass_power hp j⟩) n

theorem mass_nonneg (n : ℕ) : 0 ≤ D.coeff false n := (D.u_nonneg _).trans (D.u_mass n)

/-- With m = mass and a = signed, at turns (m*a)_j = ⌊j/3⌋ + 1.
The three-term relation already gives the lower bound we need. -/
theorem turn_triple (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (j : ℕ) :
    let f := D.coeff false * D.coeff true
    f (p^(j+2)) + f (p^(j+1)) + f (p^j) = (j:ℝ) + 3 := by
  let f := D.coeff false * D.coeff true
  have he : D.invCoeff true * f = D.coeff false := by
    unfold f
    rw [mul_left_comm, D.inverse, mul_one]
  have h := congrArg (fun v : ArithmeticFunction ℝ => v (p^(j+2))) he
  change (D.invCoeff true * f) (p^(j+2)) = D.coeff false (p^(j+2)) at h
  rw [eval_pow hp, D.split_mass hp hm, sum_range_succ', sum_range_succ', sum_range_succ'] at h
  simp only [D.inv_at_power true hp, localInv, hm, ha, zero_mul, sum_const_zero,
    show j+2-1 = j+1 by omega, Nat.add_sub_cancel, Nat.sub_zero] at h
  push_cast at h
  change f (p^(j+2)) + f (p^(j+1)) + f (p^j) = _
  linarith

theorem turn_floor (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (j : ℕ) :
    (D.coeff false * D.coeff true) (p^j) = ((j/3 : ℕ) : ℝ) + 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j, ih with
    | 0, _ => simp [D.coeff_unit]
    | 1, _ => rw [eval_pow hp]; norm_num [sum_range_succ, D.coeff_unit, hm, ha]
    | 2, ih =>
      have h := D.turn_triple hp hm ha 0
      dsimp only at h
      rw [ih 1 (by omega), ih 0 (by omega)] at h
      norm_num at h ⊢
      linarith
    | j+3, ih =>
      have h := D.turn_triple hp hm ha j
      have k := D.turn_triple hp hm ha (j+1)
      dsimp only at h k
      rw [ih j (by omega)] at h
      rw [show (j+3)/3 = j/3 + 1 by omega]
      push_cast at k ⊢
      linarith


theorem u_cube_support (hp : p.Prime) (j : ℕ) (hj : 6 < j) :
    (D.u*D.u*D.u) (p^j) = 0 := by
  have hz (k : ℕ) (hk : 2 < k) : D.u (p^k) = 0 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [hr, add_comm, D.u_apply, D.inv_at_power true hp, localInv, abs_zero]
  rw [eval_pow hp]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : 2 < j-i
  · rw [hz _ hi, mul_zero]
  rw [eval_pow hp]
  suffices (∑ k ∈ range (i+1), D.u (p^k) * D.u (p^(i-k))) = 0 by rw [this, zero_mul]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : 2 < k
  · rw [hz _ hk, zero_mul]
  · rw [hz (i-k) (by omega), mul_zero]

theorem u_cube_turn (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (j : ℕ) :
    (D.u*D.u*D.u) (p^j) ≤ ∑ i ∈ range (j+1), ((i:ℝ)+1) := by
  by_cases hj : 6 < j
  · rw [D.u_cube_support hp j hj]
    exact sum_nonneg fun _ _ => by positivity
  have h : j ≤ 6 := by omega
  simp only [eval_pow hp, D.u_apply, D.inv_at_power true hp]
  interval_cases j <;> norm_num [sum_range_succ, localInv, hm, ha]

theorem u_square_nonneg (hp : p.Prime) (j : ℕ) : 0 ≤ (D.u*D.u) (p^j) := by
  rw [eval_pow hp]
  exact sum_nonneg fun i _ => mul_nonneg (D.u_nonneg _) (D.u_nonneg _)

theorem u_cube_nonneg (hp : p.Prime) (j : ℕ) : 0 ≤ (D.u*D.u*D.u) (p^j) := by
  rw [eval_pow hp]
  exact sum_nonneg fun i _ => mul_nonneg (D.u_square_nonneg hp i) (D.u_nonneg _)

theorem cube_power (hp : p.Prime) (j : ℕ) :
    (D.u*D.u*D.u) (p^j) ≤ (D.coeff false * D.coeff false * D.coeff true) (p^j) := by
  rcases D.prime_types hp with ⟨he,_⟩ | ⟨hm,ha⟩
  · rw [eval_pow hp, eval_pow hp]
    refine sum_le_sum fun i _ => ?_
    rw [← D.equal_powers hp he]
    refine mul_le_mul ?_ (D.u_mass_power hp _) (D.u_nonneg _) ?_
    · rw [eval_pow hp, eval_pow hp]
      exact sum_le_sum fun k _ => mul_le_mul (D.u_mass_power hp _) (D.u_mass_power hp _)
        (D.u_nonneg _) (D.mass_power_nonneg hp _)
    · rw [eval_pow hp]
      exact sum_nonneg fun k _ => mul_nonneg (D.mass_power_nonneg hp _) (D.mass_power_nonneg hp _)
  · refine (D.u_cube_turn hp hm ha j).trans ?_
    rw [mul_assoc, eval_pow hp]
    refine sum_le_sum fun i _ => ?_
    rw [D.split_mass hp hm, D.turn_floor hp hm ha]
    exact le_mul_of_one_le_right (by positivity) (by simp)

theorem cube (n : ℕ) :
    (D.u*D.u*D.u) n ≤ (D.coeff false * D.coeff false * D.coeff true) n :=
  compare_powers ((D.u_mul.mul D.u_mul).mul D.u_mul)
    (((D.multiplicative false).mul (D.multiplicative false)).mul (D.multiplicative true))
    (fun _ hp j => ⟨D.u_cube_nonneg hp j, D.cube_power hp j⟩) n

#print axioms compare_powers
#print axioms split_mass
#print axioms mass_nonneg
#print axioms u_mass
#print axioms turn_triple
#print axioms turn_floor
#print axioms u_cube_support
#print axioms u_cube_turn
#print axioms cube_power
#print axioms cube
end CubeData
end E31

