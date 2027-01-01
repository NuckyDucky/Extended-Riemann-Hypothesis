import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.List.Induction

namespace PaintLaws.UnitaryWords
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

abbrev Real3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Vec3 := Fin 3 → ℂ

def liftReal (R : Real3) : Mat3 := R.map (algebraMap ℝ ℂ)
def phase (z : ℂ) : Mat3 := diagonal (fun i => if i = 2 then z else 1)
def W (z : ℂ) (R : Real3) : Mat3 := phase z * liftReal R
def word (z : ℂ) (rs : List Real3) : Mat3 := (rs.map (W z)).prod

theorem lift_unitary {R : Real3} (hR : Rᵀ * R = 1) :
    liftReal R ∈ unitaryGroup (Fin 3) ℂ := by
  have ht : (liftReal R)ᴴ = liftReal Rᵀ := by
    ext i j
    simp [liftReal]
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose, ht]
  unfold liftReal
  rw [← Matrix.map_mul, hR, Matrix.map_one _ (map_zero _) (map_one _)]

theorem phase_unitary {z : ℂ} (hz : ‖z‖ = 1) :
    phase z ∈ unitaryGroup (Fin 3) ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose, phase, diagonal_conjTranspose, diagonal_mul_diagonal,
    diagonal_eq_one]
  funext i
  by_cases hi : i = 2 <;> simp [hi, Complex.conj_mul', hz]

theorem W_unitary {z : ℂ} (hz : ‖z‖ = 1) {R : Real3} (hR : Rᵀ * R = 1) :
    W z R ∈ unitaryGroup (Fin 3) ℂ :=
  (unitaryGroup (Fin 3) ℂ).mul_mem (phase_unitary hz) (lift_unitary hR)

theorem word_unitary {z : ℂ} (hz : ‖z‖ = 1) {rs : List Real3}
    (hrs : ∀ R ∈ rs, Rᵀ * R = 1) : word z rs ∈ unitaryGroup (Fin 3) ℂ := by
  induction rs with
  | nil => exact (unitaryGroup (Fin 3) ℂ).one_mem
  | cons R rs ih =>
    exact (unitaryGroup (Fin 3) ℂ).mul_mem (W_unitary hz (hrs R (by simp)))
      (ih fun S h => hrs S (List.mem_cons_of_mem _ h))

theorem word_inverse {z : ℂ} (hz : ‖z‖ = 1) {rs : List Real3}
    (hrs : ∀ R ∈ rs, Rᵀ * R = 1) :
    (word z rs)ᴴ * word z rs = 1 ∧ word z rs * (word z rs)ᴴ = 1 :=
  word_unitary hz hrs

theorem word_nonzero {z : ℂ} (hz : ‖z‖ = 1) {rs : List Real3}
    (hrs : ∀ R ∈ rs, Rᵀ * R = 1) {x : Vec3} (hx : x ≠ 0) :
    word z rs *ᵥ x ≠ 0 := by
  intro h
  have he := congrArg (fun v => (word z rs)ᴴ *ᵥ v) h
  simp only [mulVec_mulVec, (word_inverse hz hrs).1, one_mulVec, mulVec_zero] at he
  exact hx he

theorem word_hermitian {z : ℂ} (hz : ‖z‖ = 1) {rs : List Real3}
    (hrs : ∀ R ∈ rs, Rᵀ * R = 1) (x y : Vec3) :
    star (word z rs *ᵥ x) ⬝ᵥ (word z rs *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, (word_inverse hz hrs).1,
    one_mulVec]

private theorem hermitian_sq (x : Vec3) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

theorem word_norm_sq {z : ℂ} (hz : ‖z‖ = 1) {rs : List Real3}
    (hrs : ∀ R ∈ rs, Rᵀ * R = 1) (x : Vec3) :
    ∑ i, ‖(word z rs *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← hermitian_sq, ← hermitian_sq, word_hermitian hz hrs]

/-- The upper left 2 × 2 block in the original coordinate order. -/
def corner (M : Mat3) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix Fin.castSucc Fin.castSucc

theorem corner_step (M : Mat3) (R : Real3) :
    corner (M * W 0 R) = corner M * corner (liftReal R) := by
  ext i j
  simp [corner, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    W, phase]

/-- At zero the third row is erased after every factor. No orthogonality needed. -/
theorem corner_word_zero (rs : List Real3) :
    corner (word 0 rs) = (rs.map (fun R => corner (liftReal R))).prod := by
  induction rs using List.reverseRecOn with
  | nil =>
    ext i j
    simp [corner, word, Matrix.one_apply]
  | append_singleton rs R ih =>
    simp only [word, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, corner_step] at *
    rw [ih]

#print axioms W_unitary
#print axioms word_unitary
#print axioms word_inverse
#print axioms word_nonzero
#print axioms word_hermitian
#print axioms word_norm_sq
#print axioms corner_word_zero

end
end PaintLaws.UnitaryWords
