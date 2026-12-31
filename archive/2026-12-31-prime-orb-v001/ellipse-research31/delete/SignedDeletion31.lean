import FreeMask31
import EllipseInverse
noncomputable section
namespace E31.Deletion
open Finset ArithmeticFunction
open FieldTarget.CylinderThesis.Ellipse.Product
theorem signed_delete (D n : ℕ) :
    (cut (supported D) (invCoeff true) * coeff true) n =
      if n.Coprime D then coeff true n else 0 := by
  rw [delete D (multiplicative true) (inv_multiplicative true) (inverse true), cut_apply]

#print axioms signed_delete
theorem signed_bound (hs : Sharp (coeff true)) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime (∏ p ∈ P, p)), (coeff true n : ℂ) * h n‖ ≤
      c * Real.sqrt N * ∏ p ∈ P, (1 + |coeff true p| / (Real.sqrt p * Nat.gcd c p)
        + |coeff false p - 1| / ((p:ℝ) * Nat.gcd c (p^2))) := by
  have he := delete_bound (multiplicative true) (inv_multiplicative true) (inverse true)
    (fun p h j => by rw [inv_power true h]; rfl) hs P hP hc hp hh N
  have heq : (∏ p ∈ P, (1 + cost c (invCoeff true) p + cost c (invCoeff true) (p^2))) =
      ∏ p ∈ P, (1 + |coeff true p| / (Real.sqrt p * Nat.gcd c p)
        + |coeff false p - 1| / ((p:ℝ) * Nat.gcd c (p^2))) := by
    refine prod_congr rfl fun p hmem => ?_
    have h1 : invCoeff true p = -coeff true p := by
      simpa [localInv] using inv_power true (hP p hmem) 1
    simp [cost, h1, inv_power true (hP p hmem), localInv, determinant,
      Real.sqrt_sq (Nat.cast_nonneg p)]
  rw [heq] at he
  simpa only [partialSum, sum_filter, cut_apply, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul] using he

theorem signed_free (hs : Sharp (coeff true))
    (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ p ∈ Q, Nat.Prime p) {c : ℕ} (hc : 0 < c) (hd : ∀ p ∈ Q, p ∣ c)
    {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (hh : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime (∏ p ∈ P, p) ∧ n.Coprime (∏ p ∈ Q, p)),
        (coeff true n : ℂ) * h n‖ ≤
      c * Real.sqrt X * ∑ d ∈ ((∏ p ∈ P, p)^2).divisors.filter (fun d => d ≤ ⌊X⌋₊),
        cost c (invCoeff true) d :=
  free_mask (multiplicative true) (inv_multiplicative true) (inverse true)
    (fun p h j => by rw [inv_power true h]; rfl) hs P Q hP hQ hc hd hp hh hX

#print axioms signed_free

theorem ramified : coeff false 23 - 1 = 0 := by
  simpa using sub_eq_zero.mpr (at_ramified false 1)


#print axioms signed_bound
#print axioms ramified
end E31.Deletion





