import CubeBase31
import EllipseInverse
import Mathlib.Tactic.FinCases

noncomputable section
namespace E31
open Finset ArithmeticFunction S3Windows
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

variable {p : ℕ}
theorem prime_types (hp : p.Prime) :
    (coeff false p = coeff true p ∧
      (coeff false p = 0 ∨ coeff false p = 1 ∨ coeff false p = 2)) ∨
    (coeff false p = 2 ∧ coeff true p = -1) := by
  by_cases h : p = 23
  · subst p
    have he (c : Bool) : coeff c 23 = 1 := by simpa using at_ramified c 1
    simp [he]
  obtain ⟨g,hg⟩ := regular hp h
  rw [(first_regular hp hg).1, (first_regular hp hg).2]
  rcases g with ⟨b,i⟩
  cases b <;> fin_cases i <;> norm_num [parity, paint]


def ellipseCube : CubeData where
  coeff := coeff
  invCoeff := invCoeff
  multiplicative := multiplicative
  inv_multiplicative := inv_multiplicative
  inverse := inverse
  inv_power := by
    intro c p hp j
    rw [inv_power c hp]
    match j with
    | 0 | 1 | 2 | _+3 => rfl
  recurrence := fun c {_} hp j => recurrence c hp j
  prime_types := fun {_} hp => prime_types hp

abbrev u := ellipseCube.u
theorem u_apply (n : ℕ) : u n = |invCoeff true n| := rfl
theorem u_nonneg (n : ℕ) : 0 ≤ u n := ellipseCube.u_nonneg n
theorem u_mass (n : ℕ) : u n ≤ coeff false n := ellipseCube.u_mass n
theorem mass_nonneg (n : ℕ) : 0 ≤ coeff false n := ellipseCube.mass_nonneg n

theorem cube (n : ℕ) :
    (u*u*u) n ≤ (coeff false * coeff false * coeff true) n := ellipseCube.cube n

theorem turn_two : coeff false 2 = 2 ∧ coeff true 2 = -1 := by
  have h : Rule ((2:ℕ):ℤ) (false,1) := from_other two_balance
  have t := first_regular Nat.prime_two h
  norm_num [parity, paint] at t
  exact t

#print axioms turn_two
#print axioms prime_types
#print axioms ellipseCube
#print axioms mass_nonneg
#print axioms u_mass
#print axioms cube
end E31

