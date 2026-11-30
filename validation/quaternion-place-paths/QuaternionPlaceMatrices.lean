import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-! A split quadratic plane in the integral quaternions retains both places
after reduction. The matrix construction works over prime-power rings as
well as fields when the two roots are distinct modulo the prime. -/

namespace FieldTarget.QuaternionPlaceMatrices

section Coordinates

variable {R : Type*} [CommRing R]

def placeMatrix (r : R) (q : Quaternion R) : Matrix (Fin 2) (Fin 2) R :=
  !![q.re + r * q.imJ, q.imI - r * q.imK;
    -q.imI - r * q.imK, q.re - r * q.imJ]

private def recoverQuaternion (r half : R) (A : Matrix (Fin 2) (Fin 2) R) : Quaternion R :=
  ⟨half * (A 0 0 + A 1 1), half * (A 0 1 - A 1 0),
    -r * half * (A 0 0 - A 1 1), r * half * (A 0 1 + A 1 0)⟩

theorem placeMatrix_mul (r : R) (hr : r ^ 2 = -1) (q w : Quaternion R) :
    placeMatrix r (q * w) = placeMatrix r q * placeMatrix r w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [placeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(q.imJ * w.imJ + q.imK * w.imK) * hr
  · linear_combination (q.imJ * w.imK - q.imK * w.imJ) * hr
  · linear_combination (q.imK * w.imJ - q.imJ * w.imK) * hr
  · linear_combination -(q.imJ * w.imJ + q.imK * w.imK) * hr

/-- The two-place matrix retains all four quaternion coordinates. -/
def placeMatrixEquiv (r half : R) (hr : r ^ 2 = -1) (hh : 2 * half = 1) :
    Quaternion R ≃+* Matrix (Fin 2) (Fin 2) R where
  toFun := placeMatrix r
  invFun := recoverQuaternion r half
  left_inv q := by
    apply Quaternion.ext <;> simp [placeMatrix, recoverQuaternion]
    · linear_combination q.re * hh
    · linear_combination q.imI * hh
    · linear_combination -(2 * half * q.imJ) * hr + q.imJ * hh
    · linear_combination -(2 * half * q.imK) * hr + q.imK * hh
  right_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [placeMatrix, recoverQuaternion]
    · linear_combination -(half * (A 0 0 - A 1 1)) * hr + A 0 0 * hh
    · linear_combination -(half * (A 0 1 + A 1 0)) * hr + A 0 1 * hh
    · linear_combination -(half * (A 0 1 + A 1 0)) * hr + A 1 0 * hh
    · linear_combination (half * (A 0 0 - A 1 1)) * hr + A 1 1 * hh
  map_mul' := placeMatrix_mul r hr
  map_add' q w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [placeMatrix] <;> ring

theorem placeMatrix_det (r : R) (hr : r ^ 2 = -1) (q : Quaternion R) :
    (placeMatrix r q).det = Quaternion.normSq q := by
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  simp [placeMatrix]
  linear_combination -(q.imJ ^ 2 + q.imK ^ 2) * hr

def quadraticPlane (a b : R) : Quaternion R := ⟨a, 0, b, 0⟩

/-- Moving a perpendicular quaternion across the quadratic plane conjugates the plane value. -/
theorem perpendicular_swaps (a b c d : R) :
    quadraticPlane a b * (⟨0, c, 0, d⟩ : Quaternion R) =
      (⟨0, c, 0, d⟩ : Quaternion R) * quadraticPlane a (-b) := by
  apply Quaternion.ext <;> simp [quadraticPlane] <;> ring

theorem perpendicular_swaps_powers (a b c d : R) (m : ℕ) :
    quadraticPlane a b ^ m * (⟨0, c, 0, d⟩ : Quaternion R) =
      (⟨0, c, 0, d⟩ : Quaternion R) * quadraticPlane a (-b) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [pow_succ]
      rw [mul_assoc, perpendicular_swaps, ← mul_assoc, ih, mul_assoc]

/-- An ordinary integral quaternion of norm five normalizes the quadratic plane. -/
def normFive : Quaternion R := ⟨0, 1, 0, 2⟩

theorem normFive_swaps_quadratic_places (a b : R) :
    quadraticPlane a b * normFive = normFive * quadraticPlane a (-b) :=
  perpendicular_swaps a b 1 2

end Coordinates

private theorem intQuaternion_isUnit_of_normSq {q : Quaternion ℤ} (h : IsUnit (Quaternion.normSq q)) :
    IsUnit q := by
  have hnorm : Quaternion.normSq q = 1 := by
    rcases Int.isUnit_iff.mp h with h | h
    · exact h
    · have hnonneg := Quaternion.normSq_nonneg (a := q)
      omega
  exact ⟨⟨q, star q, by simpa [hnorm] using q.self_mul_star,
    by simpa [hnorm] using q.star_mul_self⟩, rfl⟩

theorem intQuaternion_irreducible_of_prime_norm {q : Quaternion ℤ} (hp : Prime (Quaternion.normSq q)) :
    Irreducible q := by
  refine ⟨fun h ↦ hp.not_isUnit (h.map Quaternion.normSq), fun a b h ↦ ?_⟩
  have hmul := congrArg Quaternion.normSq h
  rw [map_mul] at hmul
  exact (hp.irreducible.isUnit_or_isUnit hmul).imp
    intQuaternion_isUnit_of_normSq intQuaternion_isUnit_of_normSq

/-- The Gaussian factors and the place exchange are prime-norm quaternions. -/
theorem prime_norms_at_73_and_5 :
    Quaternion.normSq (quadraticPlane (3 : ℤ) 8) = 73 ∧
      Quaternion.normSq (quadraticPlane (3 : ℤ) (-8)) = 73 ∧
      Quaternion.normSq (normFive : Quaternion ℤ) = 5 := by
  norm_num [Quaternion.normSq_def', quadraticPlane, normFive]

theorem irreducibles_and_factorization_at_73 :
    Irreducible (quadraticPlane (3 : ℤ) 8) ∧ Irreducible (quadraticPlane (3 : ℤ) (-8)) ∧
      Irreducible (normFive : Quaternion ℤ) ∧
      quadraticPlane (3 : ℤ) 8 * quadraticPlane 3 (-8) = quadraticPlane 73 0 := by
  refine ⟨intQuaternion_irreducible_of_prime_norm (prime_norms_at_73_and_5.1 ▸ (by decide +kernel)),
    intQuaternion_irreducible_of_prime_norm (prime_norms_at_73_and_5.2.1 ▸ (by decide +kernel)),
    intQuaternion_irreducible_of_prime_norm (prime_norms_at_73_and_5.2.2 ▸ (by decide +kernel)), ?_⟩
  apply Quaternion.ext <;> norm_num [quadraticPlane]

theorem placeMatrix_at_73 :
    placeMatrix (27 : ZMod 73) (quadraticPlane 3 8) = !![0, 0; 0, 6] ∧
      placeMatrix (27 : ZMod 73) (quadraticPlane 3 (-8)) = !![6, 0; 0, 0] ∧
      placeMatrix (27 : ZMod 73) normFive = !![0, 20; 18, 0] := by
  decide +kernel

theorem placeMatrix_at_73_squared :
    (4553 : ZMod (73 ^ 2)) ^ 2 = -1 ∧
      (2 : ZMod (73 ^ 2)) * 2665 = 1 ∧
      placeMatrix (4553 : ZMod (73 ^ 2)) (quadraticPlane 3 8) = !![4453, 0; 0, 882] ∧
      placeMatrix (4553 : ZMod (73 ^ 2)) (quadraticPlane 3 (-8)) = !![882, 0; 0, 4453] := by
  decide +kernel

#print axioms placeMatrixEquiv
#print axioms placeMatrix_det
#print axioms perpendicular_swaps_powers
#print axioms normFive_swaps_quadratic_places
#print axioms irreducibles_and_factorization_at_73
#print axioms placeMatrix_at_73
#print axioms placeMatrix_at_73_squared

end FieldTarget.QuaternionPlaceMatrices
