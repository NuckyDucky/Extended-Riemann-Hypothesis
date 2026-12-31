import EllipseInverse
import Eps31
import Box31
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

noncomputable section
namespace E31.Mass
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows E31.Eps E31.Box
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- The reciprocity calculation also appears as a private lemma in
LiuAverageQuadratic and Discriminant23QuadraticResidue. -/
theorem reciprocity {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 p := by
  have hp : p.Prime := Fact.out
  have hRec := legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by decide) h2
  simp only [Nat.cast_ofNat] at hRec
  rw [legendreSym.at_neg h2, hRec, ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr h2)]
  norm_num only [show 23 / 2 = 11 by decide, pow_mul, show (-1 : ℤ) ^ 11 = -1 by decide]
  rw [← mul_assoc, ← mul_pow]
  simp

theorem inert_iff (p : ℕ) [NeZero p] :
    Inert (p : ℤ) ↔ ¬ IsSquare ((-23 : ℤ) : ZMod p) := by
  constructor
  · rintro hi ⟨x,hx⟩
    apply hi x.val
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, pow_two, ← hx]
    simp
  · intro h t ht
    apply h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, pow_two] at ht
    exact ⟨(t : ZMod p), by rw [Int.cast_neg, ← eq_neg_of_add_eq_zero_left ht]⟩

theorem prime_value {p : ℕ} (hp : p.Prime) :
    coeff false p = 1 + epsilon p := by
  by_cases h23 : p = 23
  · subst p
    have h : coeff false 23 = 1 := by simpa using at_ramified false 1
    rw [h,epsilon_eq]
    have hz : legendreSym 23 (↑(23 : ℕ)) = 0 := (legendreSym.eq_zero_iff 23 _).mpr (by rw [Int.cast_natCast, ZMod.natCast_self])
    rw [hz, Int.cast_zero, add_zero]
  by_cases h2 : p = 2
  · subst p
    rw [(first_regular hp (by simpa using from_other two_balance :
      Rule (↑(2 : ℕ) : ℤ) (false,1))).1]
    change 1 + ((parity (false,1) : ℤ) : ℝ) = 1 + (E31.Eps.diff 2 : ℝ)
    norm_num [parity, E31.Eps.diff, pref, table]
  let : Fact p.Prime := ⟨hp⟩
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h₂ : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have h' : p ∣ 2 := by exact_mod_cast hd
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left hp.ne_one)
  have h₂₃ : ¬ (p:ℤ) ∣ 23 := by
    intro hd
    have h' : p ∣ 23 := by exact_mod_cast hd
    exact h23 ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp h' |>.resolve_left hp.ne_one)
  rw [epsilon_eq, ← reciprocity h2]
  by_cases hi : Inert (p:ℤ)
  · rw [(first_regular hp (from_inert hp' h₂ hi)).1,
      (legendreSym.eq_neg_one_iff p).mpr ((inert_iff p).mp hi)]
    rfl
  have hn : ((-23 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    exact h₂₃
  have hs : IsSquare ((-23 : ℤ) : ZMod p) := by
    by_contra h
    exact hi ((inert_iff p).mpr h)
  rw [(legendreSym.eq_one_iff p hn).mpr hs]
  unfold Inert at hi
  push Not at hi
  obtain ⟨t,ht⟩ := hi
  rcases isotropic_rep hp' (by exact_mod_cast hp.pos) h₂ ht with ⟨⟨x,y⟩,ha⟩|⟨⟨x,y⟩,hb⟩
  · rw [(first_regular hp (from_principal (principal_balance hp' h₂ h₂₃ ha))).1]
    rfl
  · rw [(first_regular hp (from_other (other_balance hp' h₂ h₂₃ hb))).1]
    rfl

theorem determinant_eq {p : ℕ} (hp : p.Prime) : determinant p = epsilon p := by
  rw [determinant, prime_value hp, add_sub_cancel_left]

theorem mass_step {p : ℕ} (hp : p.Prime) (j : ℕ) :
    coeff false (p^(j+1)) = coeff false (p^j) + epsilon (p^(j+1)) := by
  induction j with
  | zero => simp only [Nat.zero_add,pow_zero,pow_one,coeff_unit,prime_value hp]
  | succ j ih =>
    rw [recurrence false hp j, determinant_eq hp, prime_value hp, pow_succ p (j+1), epsilon_mul]
    rw [ih]
    ring

theorem prime_power {p : ℕ} (hp : p.Prime) (j : ℕ) :
    coeff false (p^j) = ∑ i ∈ Finset.range (j+1), epsilon (p^i) := by
  induction j with
  | zero => simp [coeff_unit, epsilon_eq]
  | succ j ih => rw [Finset.sum_range_succ, mass_step hp, ih]

theorem identity : coeff false = ones * epsilon := by
  have ho : ones.IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    refine ⟨ones_val (by decide), ?_⟩
    intro a b ha hb _
    rw [ones_val (Nat.pos_of_ne_zero (mul_ne_zero ha hb)),
      ones_val (Nat.pos_of_ne_zero ha), ones_val (Nat.pos_of_ne_zero hb), one_mul]
  have he : epsilon.IsMultiplicative := by
    exact ⟨by simp [epsilon_eq], fun {_ _} _ => epsilon_mul _ _⟩
  rw [mul_comm ones epsilon]
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (multiplicative false) _ (he.mul ho)).mpr
  intro p j hp
  rw [prime_power hp, eval_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ones_val (pow_pos hp.pos _), mul_one]

theorem harmonic_bound (Y : ℕ) :
    H (coeff false) Y ≤ (5401/2520) * H ones Y := by
  rw [identity]
  exact mass_eps Eps.bound Y

theorem count {n : ℕ} (hn : n ≠ 0) :
    coeff false n = ((reps A n : ℝ) + 2 * (reps B n : ℝ)) / 2 := by
  rw [coeff_at _ hn]
  simp [raw, mass]

theorem nonneg (n : ℕ) : 0 ≤ coeff false n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [count hn]
  unfold reps
  positivity

theorem inverse_square (c : Bool) {p : ℕ} (hp : p.Prime) :
    invCoeff c (p^2) = epsilon p := by
  rw [inv_power c hp]
  exact determinant_eq hp

#print axioms count
#print axioms nonneg
#print axioms inverse_square
#print axioms reciprocity
#print axioms inert_iff
#print axioms prime_value
#print axioms determinant_eq
#print axioms mass_step
#print axioms prime_power
#print axioms identity
#print axioms harmonic_bound
end E31.Mass



