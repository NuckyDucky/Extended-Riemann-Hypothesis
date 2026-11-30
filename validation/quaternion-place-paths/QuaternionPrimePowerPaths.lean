import QuaternionPlaceMatrices
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Retain the two places of norm 73 through every prime power, then compare
their ordered quadratic-character weights with the scalar Euler-log term. -/

namespace FieldTarget.QuaternionPrimePowerPaths

open QuaternionPlaceMatrices

section Powers

variable {R : Type*} [CommRing R]

/-- Crossing the norm-five factor exchanges the places at the same exponent. -/
theorem normFive_swaps_prime_powers (a b : R) (m : ℕ) :
    quadraticPlane a b ^ m * normFive = normFive * quadraticPlane a (-b) ^ m :=
  perpendicular_swaps_powers a b 1 2 m

end Powers

theorem prime73_power_norms (m : ℕ) :
    Quaternion.normSq (quadraticPlane (3 : ℤ) 8 ^ m) = 73 ^ m ∧
      Quaternion.normSq (quadraticPlane (3 : ℤ) (-8) ^ m) = 73 ^ m := by
  simp only [map_pow, prime_norms_at_73_and_5.1, prime_norms_at_73_and_5.2.1, and_self]

private abbrev F73 := ZMod 73
local instance : Fact (Nat.Prime 73) := ⟨by decide +kernel⟩

private def matrix73 : Quaternion F73 ≃+* Matrix (Fin 2) (Fin 2) F73 :=
  placeMatrixEquiv 27 37 (by decide +kernel) (by decide +kernel)

theorem places_at_positive_power (m : ℕ) (hm : m ≠ 0) :
    placeMatrix (27 : F73) ((quadraticPlane 3 8) ^ m) = !![0, 0; 0, 6 ^ m] ∧
    placeMatrix (27 : F73) ((quadraticPlane 3 (-8)) ^ m) = !![6 ^ m, 0; 0, 0] := by
  have hplus : matrix73 (quadraticPlane 3 8) = Matrix.diagonal ![0, 6] := by
    change placeMatrix (27 : F73) (quadraticPlane 3 8) = _
    rw [placeMatrix_at_73.1]
    decide +kernel
  have hminus : matrix73 (quadraticPlane 3 (-8)) = Matrix.diagonal ![6, 0] := by
    change placeMatrix (27 : F73) (quadraticPlane 3 (-8)) = _
    rw [placeMatrix_at_73.2.1]
    decide +kernel
  change matrix73 ((quadraticPlane 3 8) ^ m) = _ ∧
    matrix73 ((quadraticPlane 3 (-8)) ^ m) = _
  rw [map_pow, map_pow, hplus, hminus, Matrix.diagonal_pow, Matrix.diagonal_pow]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hm]

theorem places_distinct_at_positive_power (m : ℕ) (hm : m ≠ 0) :
    placeMatrix (27 : F73) ((quadraticPlane 3 8) ^ m) ≠
      placeMatrix (27 : F73) ((quadraticPlane 3 (-8)) ^ m) := by
  rw [(places_at_positive_power m hm).1, (places_at_positive_power m hm).2]
  intro h
  have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) F73 ↦ A 0 0) h
  have h6 : IsUnit (6 : F73) := (ZMod.isUnit_iff_coprime 6 73).2 (by decide +kernel)
  exact (h6.pow m).ne_zero h₀.symm

/-- Evaluate the archived quartic radicand at the two residues of the Gaussian unit. -/
private def quarticRadicand (r : F73) : F73 := -5045155 + 1027708 * r

def placeCharacter (r : F73) : ℤ := if ∃ t : F73, t ^ 2 = quarticRadicand r then 1 else -1

theorem characters_at_73 : placeCharacter 27 = -1 ∧ placeCharacter (-27) = 1 := by
  decide +kernel

/-- The two Euler-log coefficients before multiplying by `log 73`. -/
def markedEulerCoefficient (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![placeCharacter 27 ^ m, placeCharacter (-27) ^ m]

theorem ordered_coefficients_and_trace (m : ℕ) :
    markedEulerCoefficient m 0 0 = (-1) ^ m ∧ markedEulerCoefficient m 1 1 = 1 ∧
      (markedEulerCoefficient m).trace = (-1) ^ m + 1 := by
  simp [markedEulerCoefficient, characters_at_73.1, characters_at_73.2, Fin.sum_univ_two]

theorem odd_coefficient_cancels_both_places_survive (m : ℕ) :
    (markedEulerCoefficient (2 * m + 1)).trace = 0 ∧
      placeMatrix (27 : F73) ((quadraticPlane 3 8) ^ (2 * m + 1)) ≠
        placeMatrix (27 : F73) ((quadraticPlane 3 (-8)) ^ (2 * m + 1)) := by
  refine ⟨?_, places_distinct_at_positive_power _ (by omega)⟩
  rw [(ordered_coefficients_and_trace _).2.2, pow_add, pow_mul]
  norm_num

#print axioms normFive_swaps_prime_powers
#print axioms prime73_power_norms
#print axioms places_at_positive_power
#print axioms characters_at_73
#print axioms ordered_coefficients_and_trace
#print axioms odd_coefficient_cancels_both_places_survive

end FieldTarget.QuaternionPrimePowerPaths
