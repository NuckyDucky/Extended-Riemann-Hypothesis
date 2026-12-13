import CylinderCornerInteraction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The recorded quaternion turn, its six signed axis labels, and transport through
three independently chosen frames. -/

namespace CylinderTripletFrames

open PrimeHorn.InnerPaint
open scoped Quaternion

private instance : DecidableEq (Quaternion ℚ) := fun a b =>
  decidable_of_iff (Quaternion.equivProd ℚ a = Quaternion.equivProd ℚ b)
    (Quaternion.equivProd ℚ).injective.eq_iff

/-- Use the positive sixth of the integral turn mark as the quaternion rotor. -/
def turnRotor : ℍ[ℚ] :=
  let v := interaction .turn
  ⟨(v.re : ℚ)/6, (v.imI : ℚ)/6, (v.imJ : ℚ)/6, (v.imK : ℚ)/6⟩

theorem turnRotor_eq : turnRotor = (⟨1/2, 1/2, 1/2, -(1/2)⟩ : ℍ[ℚ]) := by
  unfold turnRotor
  rw [interaction_table.2.1]
  decide +kernel

theorem rotor_powers :
    turnRotor^3 = -1 ∧ turnRotor^6 = 1 ∧
    1 + turnRotor^2 + turnRotor^4 = 0 ∧ turnRotor^4 = -turnRotor ∧
    turnRotor * star turnRotor = 1 := by
  rw [turnRotor_eq]
  decide +kernel

/-- In the recorded orientation the first orbit starts at i and visits -k and j. -/
def axisMark (t : Fin 3) : ℍ[ℚ] := ![⟨0,1,0,0⟩, ⟨0,0,0,-1⟩, ⟨0,0,1,0⟩] t

theorem two_axis_cycles : ∀ t : Fin 3,
    turnRotor * axisMark t * star turnRotor = axisMark (t+1) ∧
    turnRotor * (-axisMark t) * star turnRotor = -axisMark (t+1) := by
  rw [turnRotor_eq]
  decide +kernel

/-- At every cyclic offset, reversing the order or negating all three axes
    changes the sign of the quaternion product. Offset zero starts with `i, -k, j`. -/
theorem signed_axis_triple_products : ∀ t : Fin 3,
    axisMark t * axisMark (t + 1) * axisMark (t + 2) = -1 ∧
    axisMark (t + 2) * axisMark (t + 1) * axisMark t = 1 ∧
    (-axisMark t) * (-axisMark (t + 1)) * (-axisMark (t + 2)) = 1 ∧
    (-axisMark (t + 2)) * (-axisMark (t + 1)) * (-axisMark t) = -1 := by
  decide +kernel

/-- Multiply the maps from right to left in travel order. The intermediate frames cancel. -/
theorem three_frame_product {G : Type*} [Group G] (q r s h : G) :
    (q*h*s⁻¹)*(s*h*r⁻¹)*(r*h*q⁻¹) = q*h^3*q⁻¹ := by
  simp only [pow_succ, pow_zero, one_mul]
  group

/-- One variable with integer coefficients has this factorization in any ring. -/
theorem two_cycle_polynomial {R : Type*} [Ring R] (z : R) :
    (1-z)^2*(1+z+z^2)^2 = (1-z^3)^2 := by noncomm_ring

/-- Euler matrix of A ↦ aB, B ↦ bC, C ↦ cA with commuting weights. -/
def weightedEulerMatrix {R : Type*} [CommRing R] (a b c z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, -(c*z); -(a*z), 1, 0; 0, -(b*z), 1]

theorem weighted_cycle_denominator {R : Type*} [CommRing R] (a b c z : R) :
    (weightedEulerMatrix a b c z).det = 1-(a*b*c)*z^3 := by
  simp [weightedEulerMatrix, Matrix.det_fin_three]
  ring

end CylinderTripletFrames

#print axioms CylinderTripletFrames.turnRotor_eq
#print axioms CylinderTripletFrames.rotor_powers
#print axioms CylinderTripletFrames.two_axis_cycles
#print axioms CylinderTripletFrames.signed_axis_triple_products
#print axioms CylinderTripletFrames.three_frame_product
#print axioms CylinderTripletFrames.two_cycle_polynomial
#print axioms CylinderTripletFrames.weighted_cycle_denominator
