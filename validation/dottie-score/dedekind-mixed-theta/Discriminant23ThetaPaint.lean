import Discriminant23ThetaCoupling
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Basic

/-! The three cubic labels form a reversible block. The constant Fourier
coordinate and the two ordered cubic coordinates recover the original
labels over the local ring itself. -/

namespace SuperZetaResearch.LiuComparison

open Finset Matrix

variable {R : Type*} [CommRing R]

def cubicThetaFourier (w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 1, 1; 1, w, w ^ 2; 1, w ^ 2, w]

private theorem cubic_fourier_products {w : R} (hw : w ^ 2 + w + 1 = 0) :
    cubicThetaFourier (w ^ 2) * cubicThetaFourier w = (3 : R) • (1 : Matrix (Fin 3) (Fin 3) R) ∧
    cubicThetaFourier w * cubicThetaFourier (w ^ 2) = (3 : R) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  have hw5 : w ^ 5 = w ^ 2 := by linear_combination w ^ 2 * hw3
  have hw6 : w ^ 6 = 1 := by linear_combination (w ^ 3 + 1) * hw3
  have hsum : 1 + w + w ^ 2 = 0 := by linear_combination hw
  have hsum' : 1 + w ^ 2 + w = 0 := by linear_combination hw
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cubicThetaFourier, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf
  all_goals (simp [hw3, hw4, hw5, hw6, hsum, hsum']; try ring)

theorem cubic_fourier_inverse {w t : R} (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) :
    (t • cubicThetaFourier (w ^ 2)) * cubicThetaFourier w = 1 ∧
    cubicThetaFourier w * (t • cubicThetaFourier (w ^ 2)) = 1 := by
  obtain ⟨hL, hR⟩ := cubic_fourier_products hw
  have h : t * 3 = 1 := by simpa only [mul_comm] using ht
  constructor
  · rw [smul_mul, hL, smul_smul, h, one_smul]
  · rw [Matrix.mul_smul, hR, smul_smul, h, one_smul]

/-- The positive theta coefficients in the cyclic order on one cubic fiber. -/
def cubicThetaMix (t w u v : R) : Matrix (Fin 3) (Fin 3) R :=
  (t • cubicThetaFourier (w ^ 2)) * diagonal ![1, u, v] * cubicThetaFourier w

private theorem cubic_fourier_apply {w : R} (hw : w ^ 2 + w + 1 = 0) (i j : Fin 3) :
    cubicThetaFourier w i j = w ^ ((i : ℕ) * (j : ℕ)) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  fin_cases i <;> fin_cases j <;> norm_num [cubicThetaFourier, hw4]

theorem cubic_theta_mix_entries {w : R} (hw : w ^ 2 + w + 1 = 0) (t u v : R) (i j : Fin 3) :
    cubicThetaMix t w u v i j =
      t * (1 + u * (w ^ 2) ^ (i : ℕ) * w ^ (j : ℕ) +
        v * (w ^ 2) ^ (2 * (i : ℕ)) * w ^ (2 * (j : ℕ))) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hwBar : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by linear_combination w * hw3 + hw
  unfold cubicThetaMix
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, cubic_fourier_apply hwBar,
    cubic_fourier_apply hw, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, pow_zero, mul_one, one_mul]
  rw [mul_comm (i : ℕ) 2]
  ring

/-- In the ordered Fourier coordinates the three multiplying factors
are exactly `1, u, v`. -/
theorem cubic_theta_mix_fourier {w t : R} (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1)
    (u v : R) :
    cubicThetaFourier w * cubicThetaMix t w u v = diagonal ![1, u, v] * cubicThetaFourier w := by
  have h := (cubic_fourier_inverse hw ht).2
  unfold cubicThetaMix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul]

/-- The coefficient change has determinant one when the two phases
are multiplied by reciprocal units. -/
theorem cubic_theta_mix_det {w t u v : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (huv : u * v = 1) :
    (cubicThetaMix t w u v).det = 1 := by
  have hF := congrArg Matrix.det (cubic_fourier_inverse hw ht).1
  simp only [Matrix.det_mul, Matrix.det_one] at hF
  have hD : (diagonal ![1, u, v] : Matrix (Fin 3) (Fin 3) R).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change (1 : R) * u * v = 1
    simpa only [one_mul] using huv
  simp only [cubicThetaMix, Matrix.det_mul, hD, mul_one, hF]

private theorem cubic_diagonal_swap {u v : R} (h : u * v = 1) :
    (diagonal ![1, v, u] : Matrix (Fin 3) (Fin 3) R) * diagonal ![1, u, v] = 1 := by
  have h' : v * u = 1 := by simpa only [mul_comm] using h
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h, h']

/-- Exchange the two nonconstant Fourier multipliers to decode the
positive coupling. The inverse uses the same coefficient ring. -/
theorem cubic_theta_mix_inverse {w t u v : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (huv : u * v = 1) :
    cubicThetaMix t w v u * cubicThetaMix t w u v = 1 := by
  let A := t • cubicThetaFourier (w ^ 2)
  let F := cubicThetaFourier w
  let D := diagonal ![1, u, v]
  let D' := diagonal ![1, v, u]
  change (A * D' * F) * cubicThetaMix t w u v = 1
  have hChange : F * cubicThetaMix t w u v = D * F := cubic_theta_mix_fourier hw ht u v
  have hDiag : D' * D = 1 := cubic_diagonal_swap huv
  calc
    _ = (A * D') * (D * F) := by rw [Matrix.mul_assoc, hChange]
    _ = A * ((D' * D) * F) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDiag, one_mul, (cubic_fourier_inverse hw ht).1]

theorem cubic_theta_recovers_labels {w t u v : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (huv : u * v = 1) (z : Fin 3 → R) :
    (cubicThetaMix t w v u).mulVec ((cubicThetaMix t w u v).mulVec z) = z := by
  rw [mulVec_mulVec, cubic_theta_mix_inverse hw ht huv, one_mulVec]

private theorem cubic_fourier_constant (w : R) (z : Fin 3 → R) :
    ((cubicThetaFourier w).mulVec z) 0 = ∑ j, z j := by
  simp [cubicThetaFourier, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem cubic_fourier_preserves_paint {w t : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (z : Fin 3 → R) :
    (cubicThetaFourier w).mulVec ((t • cubicThetaFourier (w ^ 2)).mulVec z) = z := by
  rw [mulVec_mulVec, (cubic_fourier_inverse hw ht).2, one_mulVec]

/-- The two nonconstant Fourier coordinates give an explicit chart on
the zero-sum plane of the original labels. -/
def cubicThetaPhaseEquiv {w t : R} (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) :
    (Fin 2 → R) ≃ {z : Fin 3 → R // ∑ j, z j = 0} where
  toFun f := ⟨(t • cubicThetaFourier (w ^ 2)).mulVec ![0, f 0, f 1], by
    rw [← cubic_fourier_constant w, cubic_fourier_preserves_paint hw ht]
    rfl⟩
  invFun z := ![((cubicThetaFourier w).mulVec z.val) 1, ((cubicThetaFourier w).mulVec z.val) 2]
  left_inv f := by
    simp only [cubic_fourier_preserves_paint hw ht]
    funext j
    fin_cases j <;> rfl
  right_inv z := by
    apply Subtype.ext
    have hTuple : ![0, ((cubicThetaFourier w).mulVec z.val) 1,
        ((cubicThetaFourier w).mulVec z.val) 2] = (cubicThetaFourier w).mulVec z.val := by
      funext j
      fin_cases j
      · exact (cubic_fourier_constant w z.val).trans z.property |>.symm
      · rfl
      · rfl
    change (t • cubicThetaFourier (w ^ 2)).mulVec ![0, ((cubicThetaFourier w).mulVec z.val) 1,
        ((cubicThetaFourier w).mulVec z.val) 2] = z.val
    rw [hTuple, mulVec_mulVec, (cubic_fourier_inverse hw ht).1, one_mulVec]

/-- On the zero-sum plane the mixing is exactly the two-phase
diagonal action, and this restriction has determinant one. -/
theorem cubic_theta_phase_plane {w t u v : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (huv : u * v = 1) (f : Fin 2 → R) :
    let phaseMap : Matrix (Fin 2) (Fin 2) R := diagonal ![u, v]
    (cubicThetaMix t w u v).mulVec (cubicThetaPhaseEquiv hw ht f).val =
      (cubicThetaPhaseEquiv hw ht (phaseMap.mulVec f)).val ∧ phaseMap.det = 1 := by
  dsimp [cubicThetaPhaseEquiv]
  constructor
  · have hInj : Function.Injective (cubicThetaFourier w).mulVec := by
      intro x y h
      have hx := congrArg ((t • cubicThetaFourier (w ^ 2)).mulVec) h
      simpa only [mulVec_mulVec, (cubic_fourier_inverse hw ht).1, one_mulVec] using hx
    apply hInj
    rw [mulVec_mulVec, cubic_theta_mix_fourier hw ht, ← mulVec_mulVec,
      cubic_fourier_preserves_paint hw ht, cubic_fourier_preserves_paint hw ht]
    funext j
    fin_cases j <;> simp [mulVec_diagonal]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact huv

private theorem matrix_preserves_common_ideal {ι : Type*} [Fintype ι] (I : Ideal R)
    (A : Matrix ι ι R) {z : ι → R} (hz : ∀ i, z i ∈ I) :
    ∀ i, A.mulVec z i ∈ I := by
  intro i
  exact I.sum_mem fun j _ ↦ I.mul_mem_left (A i j) (hz j)

/-- The same ideal of divisibility on all three coordinates is
preserved in both directions, including any common prime power. -/
theorem cubic_theta_common_divisibility {w t u v : R}
    (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (huv : u * v = 1)
    (I : Ideal R) (z : Fin 3 → R) :
    (∀ i, (cubicThetaMix t w u v).mulVec z i ∈ I) ↔ (∀ i, z i ∈ I) := by
  constructor
  · intro h
    have h' := matrix_preserves_common_ideal I (cubicThetaMix t w v u) h
    rwa [cubic_theta_recovers_labels hw ht huv] at h'
  · exact matrix_preserves_common_ideal I _

/-- Individual column factors commute with the mixing exactly when
they agree on the fiber, provided every coupling is a local unit. -/
theorem cubic_theta_column_weights {w t u v : R} (weights : Fin 3 → R)
    (hUnits : ∀ i j, IsUnit (cubicThetaMix t w u v i j)) :
    Commute (diagonal weights) (cubicThetaMix t w u v) ↔
      ∀ i j, weights i = weights j := by
  constructor
  · intro h i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M i j) h.eq
    rw [diagonal_mul, mul_diagonal, mul_comm (cubicThetaMix t w u v i j) (weights j)] at hij
    exact (hUnits i j).mul_left_inj.mp hij
  · intro h
    apply (commute_iff_eq _ _).mpr
    ext i j
    rw [diagonal_mul, mul_diagonal, h i j, mul_comm]

/-- A cyclic relabeling leaves the constant reading alone and
multiplies the two marked readings by the two opposite phases. -/
theorem cubic_theta_rotation_phase {w : R} (hw : w ^ 2 + w + 1 = 0) (z : Fin 3 → R) :
    (cubicThetaFourier w).mulVec (fun j ↦ z (j + 1)) =
      (diagonal ![1, w ^ 2, w] : Matrix (Fin 3) (Fin 3) R).mulVec
        ((cubicThetaFourier w).mulVec z) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cubicThetaFourier, Matrix.diagonal_apply] <;>
    ring_nf
  all_goals (simp [hw3, hw4]; try ring)

#print axioms cubic_fourier_inverse
#print axioms cubic_theta_mix_entries
#print axioms cubic_theta_mix_fourier
#print axioms cubic_theta_mix_det
#print axioms cubic_theta_mix_inverse
#print axioms cubic_theta_recovers_labels
#print axioms cubic_theta_phase_plane
#print axioms cubic_theta_common_divisibility
#print axioms cubic_theta_column_weights
#print axioms cubic_theta_rotation_phase

end SuperZetaResearch.LiuComparison
