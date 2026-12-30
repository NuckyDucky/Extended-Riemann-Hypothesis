import OrbInteger
import OrbJoin

/-!
# Twelve simultaneous tests and the four-site consequence

Distinct binary exponent classes give distinct integer widths. The
last implication supplies the four-site witness for the arithmetic proof.
-/
noncomputable section
namespace PrimeOrb.Integer
open Filter FieldTarget FieldTarget.CylinderTest

theorem double {J a b : ℕ} (hj : 0 < J) (hlt : a < b) :
    2 * (2^a/J) ≤ 2^b/J := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  rw [mul_assoc]
  have h := Nat.div_mul_le_self (2^a) J
  exact (Nat.mul_le_mul_left 2 h).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt)

theorem twelve :
    ∃ C D : ℕ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∃ q : Fin 12 → ℕ,
      (∀ i, Y ≤ q i ∧ (q i)^7 ≤ Y^38 ∧ Tests C D (q i) ∧
        ¬ RootedPrice.Fit (C+5) D (q i)) ∧
      (∀ i j, i ≠ j → 2 * q i ≤ q j ∨ 2 * q j ≤ q i) ∧
      Function.Injective q := by
  obtain ⟨C,D,J,hD,hJ,h⟩ := seventh
  refine ⟨C,D,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with Y good hy
  choose k q matchK eq lo hi testing block using fun i : Fin 12 => good i
  have apart (i j : Fin 12) (hne : i ≠ j) : 2 * q i ≤ q j ∨ 2 * q j ≤ q i := by
    have neq : k i ≠ k j := by
      intro e
      apply hne
      apply Fin.ext
      have u := matchK i
      rw [e,matchK j,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at u
      exact u.symm
    rw [eq i,eq j]
    exact (lt_or_gt_of_ne neq).imp (double hJ) (double hJ)
  refine ⟨q,fun i => ⟨lo i,hi i,testing i,block i⟩,apart,?_⟩
  intro i j eqij
  by_contra neq
  have hh := lo i
  rcases apart i j neq with h | h <;> omega

theorem failure : Four.Failure :=
  fun h => RootedPrice.cannot_buy obstruction (h.buy rfl)

theorem square : Four.Square :=
  Four.failure_iff_square.mp failure

theorem pair : type_of% (@OrbArithmetic.price_pair) :=
  Four.pair (Four.of_failure failure)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  Four.of_order_failure failure

end PrimeOrb.Integer
end
#print axioms PrimeOrb.Integer.twelve
#print axioms PrimeOrb.Integer.failure
#print axioms PrimeOrb.Integer.square
#print axioms PrimeOrb.Integer.pair
#print axioms PrimeOrb.Integer.statement
