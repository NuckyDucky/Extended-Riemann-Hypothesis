import Discriminant23ThetaCoupling193
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Complementary primitive minors in Liu §17.2, restricted to the
three-dimensional coefficient block of the discriminant -23 sextic. -/

namespace SuperZetaResearch.LiuComparison

open Matrix Polynomial
open private cubic_frame_pair_positive cubic_pair_parameters from Discriminant23ThetaCoupling
open private cubic from Discriminant23FactorialSplitMask
open private cubic_roots_coefficients from Discriminant23ThetaCoupling193

noncomputable section

section Block

variable {R A B : Type*} [CommRing R] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The unit minor of the columns and the complementary minor of the
last rows of the inverse differ by the determinant of the frame. -/
theorem primitive_complementary_det (k h : Matrix (A ⊕ B) (A ⊕ B) R)
    (hkh : k * h = 1) :
    k.toBlocks₁₁.det = k.det * h.toBlocks₂₂.det := by
  have hb : k * fromBlocks (1 : Matrix A A R) h.toBlocks₁₂ 0 h.toBlocks₂₂ =
      fromBlocks k.toBlocks₁₁ 0 k.toBlocks₂₁ (1 : Matrix B B R) := by
    have h12 := congrArg Matrix.toBlocks₁₂ hkh
    have h22 := congrArg Matrix.toBlocks₂₂ hkh
    conv at h12 => lhs; rw [← k.fromBlocks_toBlocks, ← h.fromBlocks_toBlocks, fromBlocks_multiply]
    conv at h22 => lhs; rw [← k.fromBlocks_toBlocks, ← h.fromBlocks_toBlocks, fromBlocks_multiply]
    simp at h12 h22
    conv_lhs => rw [← k.fromBlocks_toBlocks, fromBlocks_multiply]
    simp [h12, h22]
    rw [← fromBlocks_one (l := A) (m := B) (α := R)]
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂, and_self]
  have he := congrArg Matrix.det hb
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, mul_one]
    using he.symm

def primitiveDetTest (χ : Rˣ →* ℂˣ) (z : R) : ℂ := by
  classical
  exact if hz : IsUnit z then ((χ hz.unit : ℂˣ) : ℂ)⁻¹ else 0

theorem primitiveDetTest_mul_unit (χ : Rˣ →* ℂˣ) (d : Rˣ) (z : R) :
    primitiveDetTest χ ((d : R) * z) = (χ d : ℂ)⁻¹ * primitiveDetTest χ z := by
  classical
  by_cases hz : IsUnit z
  · obtain ⟨v, rfl⟩ := hz
    have hdv : (↑d * ↑v : R) = ↑(d * v) := rfl
    rw [hdv]
    simp [primitiveDetTest, mul_comm]
  · have hn : ¬ IsUnit ((d : R) * z) := fun h ↦ hz (IsUnit.mul_iff.mp h).2
    simp [primitiveDetTest, hn, hz]

theorem primitive_block_matching (χ : Rˣ →* ℂˣ) (k h : Matrix (A ⊕ B) (A ⊕ B) R)
    (hkh : k * h = 1) (d : Rˣ) (hd : (d : R) = k.det) :
    primitiveDetTest χ h.toBlocks₂₂.det = (χ d : ℂ) * primitiveDetTest χ k.toBlocks₁₁.det := by
  rw [primitive_complementary_det k h hkh, ← hd, primitiveDetTest_mul_unit]
  rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

end Block

section Cubic

variable {K : Type*} [Field K]

def positiveFrameMatrix (r : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![r 0, r 1, r 2; r 1, r 2, r 0; r 2, r 0, r 1]

/-- Oriented minors of the last two covectors, in the order of the
deleted ambient column. The central minus sign is the cofactor sign. -/
def orientedMinors (X : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K := ![
  X 1 1 * X 2 2 - X 1 2 * X 2 1,
  -(X 1 0 * X 2 2 - X 1 2 * X 2 0),
  X 1 0 * X 2 1 - X 1 1 * X 2 0]

private theorem frame_minor_algebra (r : Fin 3 → K)
    (hs : r 0 + r 1 + r 2 = 1) (hp : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = 0) :
    let k := positiveFrameMatrix r
    k * k = 1 ∧ k.det = -1 ∧ ∀ j, orientedMinors k j = -k j 0 := by
  have hd : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
    linear_combination (r 0 + r 1 + r 2 + 1) * hs - 2 * hp
  have h0 : r 0 ^ 2 - r 1 * r 2 = r 0 := by linear_combination r 0 * hs - hp
  have h1 : r 1 ^ 2 - r 2 * r 0 = r 1 := by linear_combination r 1 * hs - hp
  have h2 : r 2 ^ 2 - r 0 * r 1 = r 2 := by linear_combination r 2 * hs - hp
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [positiveFrameMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      first | linear_combination hp | linear_combination hd
  constructor
  · simp [positiveFrameMatrix, det_fin_three]
    linear_combination -(r 0 * h0 + r 1 * h1 + r 2 * h2) - hd
  · intro j
    fin_cases j <;> simp [orientedMinors, positiveFrameMatrix] <;>
      first | linear_combination -h0 | linear_combination -h1 | linear_combination -h2

def sexticPositiveRow (w u v : K) (j : Fin 3) : K :=
  cubicFramePair u v (1 / (3 * (w ^ (j : ℕ) * u))) (1 / (3 * (w ^ (2 * (j : ℕ)) * v)))

theorem sextic_positive_row_value (h3 : (3 : K) ≠ 0) {w u v : K}
    (hw : w ^ 2 + w + 1 = 0) (huv : 3 * (u * v) = 1) (j : Fin 3) :
    sexticPositiveRow w u v j =
      (1 + (3*u*u)*w^(j : ℕ) + (3*v*v)*w^(2*(j : ℕ)))/3 := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hphase : w ^ (j : ℕ) * w ^ (2 * (j : ℕ)) = 1 := by
    rw [← pow_add, show (j : ℕ) + 2 * (j : ℕ) = 3 * (j : ℕ) by omega, pow_mul, hw3, one_pow]
  have hpair : 3 * ((w ^ (j : ℕ) * u) * (w ^ (2 * (j : ℕ)) * v)) = 1 := by
    calc
      _ = w ^ (j : ℕ) * w ^ (2 * (j : ℕ)) * (3 * (u * v)) := by ring
      _ = 1 := by rw [hphase, huv, mul_one]
  rw [sexticPositiveRow, cubic_frame_pair_positive h3 huv hpair]
  ring

private theorem positive_row_symmetric (h3 : (3 : K) ≠ 0) {w u v : K}
    (hw : w ^ 2 + w + 1 = 0) (huv : 3 * (u * v) = 1) :
    let r := sexticPositiveRow w u v
    r 0 + r 1 + r 2 = 1 ∧ r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = 0 := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  let a := 3 * u * u
  let b := 3 * v * v
  have hab : a * b = 1 := by
    change (3 * u * u) * (3 * v * v) = 1
    linear_combination (3 * (u * v) + 1) * huv
  have hrow (j : Fin 3) : sexticPositiveRow w u v j =
      (1 + a * w ^ (j : ℕ) + b * w ^ (2 * (j : ℕ))) / 3 :=
    sextic_positive_row_value h3 hw huv j
  dsimp only
  simp only [hrow, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, pow_zero,
    pow_one, show 2 * 2 = 4 by decide, hw4]
  have hsq : w ^ 2 = -w - 1 := by linear_combination hw
  constructor
  · field_simp [h3]
    rw [hsq]
    ring
  · field_simp [h3]
    rw [hsq]
    linear_combination (-(a-b)^2) * hw - 3 * hab

/-- The matrix built out of the actual positive frame is its own inverse.
Every oriented complementary minor on its covector side is minus the
corresponding column entry. -/
theorem sextic_positive_primitive_minors (h3 : (3 : K) ≠ 0) {w u v : K}
    (hw : w ^ 2 + w + 1 = 0) (huv : 3 * (u * v) = 1) :
    let k := positiveFrameMatrix (sexticPositiveRow w u v)
    k * k = 1 ∧ k.det = -1 ∧ ∀ j, orientedMinors k j = -k j 0 := by
  obtain ⟨hs, hp⟩ := positive_row_symmetric h3 hw huv
  exact frame_minor_algebra _ hs hp

/-- Every good residue characteristic is allowed after passage to a
splitting field with the cubic phase. The actual roots of X³-X-1 give
the frame and the common support test for all three minors. -/
theorem sextic_root_frame_primitive_tests
    (h3 : (3 : K) ≠ 0) (h23 : (23 : K) ≠ 0)
    (hsplit : (cubic K).Splits) {w : K} (hw : w ^ 2 + w + 1 = 0) :
    ∃ a b c : K, (cubic K).roots = {a,b,c} ∧
      let u := ((w-1)*a + (w-w^2)*b)/3
      let v := ((w^2-1)*a + (w^2-w)*b)/3
      let row := sexticPositiveRow w u v
      let k := positiveFrameMatrix row
      k * k = 1 ∧ k.det = -1 ∧ (∏ j, row j) = 23 / 27 ∧
        ∀ j, IsUnit (k j 0) ∧ orientedMinors k j = -k j 0 := by
  obtain ⟨a,b,c,hr,hc,hp,hq⟩ := cubic_roots_coefficients hsplit
  refine ⟨a,b,c,hr, ?_⟩
  obtain ⟨huv, hcubes⟩ := cubic_frame_products h3 hw hc hp hq
  obtain ⟨hinv, hdet, hmin⟩ := sextic_positive_primitive_minors h3 hw huv
  refine ⟨hinv, hdet, positive_cubic_frame_row_product h3 hw huv huv hcubes rfl rfl, ?_⟩
  intro j
  refine ⟨?_, hmin j⟩
  have hn := positive_cubic_frame_no_zero_slot h3 h23 hw huv huv hcubes rfl rfl j
  fin_cases j <;> exact isUnit_iff_ne_zero.mpr hn

theorem sextic_root_frame_exists_phase [IsAlgClosed K] :
    ∃ w : K, w ^ 2 + w + 1 = 0 := by
  have hd : ((X : K[X])^2 + X + 1).degree ≠ 0 := by
    have h₂ : ((X : K[X])^2 + X).degree = 2 := by
      rw [degree_add_eq_left_of_degree_lt (by simp), degree_X_pow]
      norm_num
    rw [degree_add_eq_left_of_degree_lt (by simp [h₂]), h₂]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨w, by simpa [IsRoot.def] using hw⟩

end Cubic
end

#print axioms primitive_complementary_det
#print axioms primitiveDetTest_mul_unit
#print axioms primitive_block_matching
#print axioms sextic_positive_row_value
#print axioms sextic_positive_primitive_minors
#print axioms sextic_root_frame_primitive_tests
#print axioms sextic_root_frame_exists_phase

end SuperZetaResearch.LiuComparison
