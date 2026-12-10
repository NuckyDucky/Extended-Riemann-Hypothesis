import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace PrimeHorn.InnerPaint

open Matrix
open scoped Matrix

noncomputable section

/-- The disk swept by spinning a corner about the axis through the centered origin.
Its radius is the norm of the corner's perpendicular component when the axis is unit. -/
def projectedCornerDiskArea (axis corner : Fin 3 → ℝ) : ℝ :=
  let radial := corner - (axis ⬝ᵥ corner) • axis
  Real.pi * (radial ⬝ᵥ radial)

private theorem dot_self_nonneg (w : Fin 3 → ℝ) : 0 ≤ w ⬝ᵥ w := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (w i))

/-- A unit corner's perpendicular squared radius is one minus the squared axial height. -/
theorem projectedCornerDiskArea_eq_unit (e u : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) :
    projectedCornerDiskArea e u = Real.pi * (1 - (e ⬝ᵥ u) ^ 2) := by
  simp only [projectedCornerDiskArea, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, dotProduct_comm u e, smul_eq_mul, he, hu]
  ring

/-- In the centered three-corner frame, C's axial height is minus the sum of A's and B's. -/
theorem projectedCornerDiskArea_eq_centered (e A B C : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hC : C ⬝ᵥ C = 1) (hcenter : A + B + C = 0) :
    projectedCornerDiskArea e C = Real.pi * (1 - (e ⬝ᵥ A + e ⬝ᵥ B) ^ 2) := by
  have hh := congrArg (fun w : Fin 3 → ℝ ↦ e ⬝ᵥ w) hcenter
  simp only [dotProduct_add, dotProduct_zero] at hh
  rw [projectedCornerDiskArea_eq_unit e C he hC, show e ⬝ᵥ C = -(e ⬝ᵥ A + e ⬝ᵥ B) by linarith,
    neg_sq]

/-- The squared difference of the squared axial heights is bounded by the
Gram determinant of the two unit corners. The proof covers parallel and antiparallel corners. -/
theorem axialHeightSquare_difference_sq_le_gram (e u v : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ((e ⬝ᵥ u) ^ 2 - (e ⬝ᵥ v) ^ 2) ^ 2 ≤ 1 - (u ⬝ᵥ v) ^ 2 := by
  let a := e ⬝ᵥ u
  let b := e ⬝ᵥ v
  let z : Fin 3 → ℝ := a • u - b • v
  let n := u ⨯₃ v
  have hAxis : e ⬝ᵥ z = a ^ 2 - b ^ 2 := by
    simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, b, pow_two]
  have hCross : e ⨯₃ n = b • u - a • v := by
    simp only [n, a, b, cross_cross_eq_smul_sub_smul', dotProduct_comm u e]
  have hSwap : z ⬝ᵥ z = e ⨯₃ n ⬝ᵥ e ⨯₃ n := by
    rw [hCross]
    simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hv]
    ring
  have hCS := dot_self_nonneg (e ⨯₃ z)
  rw [cross_dot_cross, he, one_mul, dotProduct_comm z e, hAxis, ← pow_two] at hCS
  change (a ^ 2 - b ^ 2) ^ 2 ≤ _
  calc
    _ ≤ z ⬝ᵥ z := sub_nonneg.mp hCS
    _ = e ⨯₃ n ⬝ᵥ e ⨯₃ n := hSwap
    _ ≤ n ⬝ᵥ n := by
      rw [cross_dot_cross, he, one_mul, dotProduct_comm n e, ← pow_two]
      exact sub_le_self _ (sq_nonneg _)
    _ = 1 - (u ⬝ᵥ v) ^ 2 := by
      rw [show n = u ⨯₃ v by rfl, cross_dot_cross, hu, hv, one_mul, dotProduct_comm v u, ← pow_two]

/-- The disk-area difference is at most π times the norm of the two corners' cross product. -/
theorem projectedCornerDiskArea_difference_le_cross (e u v : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    |projectedCornerDiskArea e u - projectedCornerDiskArea e v| ≤
      Real.pi * Real.sqrt (u ⨯₃ v ⬝ᵥ u ⨯₃ v) := by
  rw [projectedCornerDiskArea_eq_unit e u he hu, projectedCornerDiskArea_eq_unit e v he hv,
    show Real.pi * (1 - (e ⬝ᵥ u) ^ 2) - Real.pi * (1 - (e ⬝ᵥ v) ^ 2) =
      -(Real.pi * ((e ⬝ᵥ u) ^ 2 - (e ⬝ᵥ v) ^ 2)) by ring,
    abs_neg, abs_mul, abs_of_nonneg Real.pi_pos.le,
    cross_dot_cross, hu, hv, one_mul, dotProduct_comm v u, ← pow_two]
  exact mul_le_mul_of_nonneg_left
    (Real.abs_le_sqrt (axialHeightSquare_difference_sq_le_gram e u v he hu hv)) Real.pi_pos.le

/-- The disk-area bound in terms of the other two axial heights at each centered frame. -/
theorem centeredCornerDisk_difference_le_cross (e A B C A' B' C' : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hC : C ⬝ᵥ C = 1) (hC' : C' ⬝ᵥ C' = 1)
    (hcenter : A + B + C = 0) (hcenter' : A' + B' + C' = 0) :
    |Real.pi * (1 - (e ⬝ᵥ A + e ⬝ᵥ B) ^ 2) - Real.pi * (1 - (e ⬝ᵥ A' + e ⬝ᵥ B') ^ 2)| ≤
      Real.pi * Real.sqrt (C ⨯₃ C' ⬝ᵥ C ⨯₃ C') := by
  rw [← projectedCornerDiskArea_eq_centered e A B C he hC hcenter,
    ← projectedCornerDiskArea_eq_centered e A' B' C' he hC' hcenter']
  exact projectedCornerDiskArea_difference_le_cross e C C' he hC hC'

/-- The exact difference between the bound and the squared disk difference. -/
theorem equilateralDisk_difference_slack (p q : ℝ) :
    3 * (Real.pi * (1 - p ^ 2)) * (Real.pi - Real.pi * (1 - p ^ 2)) -
      (-Real.pi * Real.sqrt 3 * p * q) ^ 2 = 3 * Real.pi ^ 2 * p ^ 2 * (1 - p ^ 2 - q ^ 2) := by
  simp only [mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- For coordinates in the unit disk, the third projected disk bounds the squared
difference of the first two. The unit circle gives the corresponding equality. -/
theorem equilateralDisk_difference_sq_le_scalar {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≤ 1) :
    (-Real.pi * Real.sqrt 3 * p * q) ^ 2 ≤
      3 * (Real.pi * (1 - p ^ 2)) * (Real.pi - Real.pi * (1 - p ^ 2)) := by
  apply sub_nonneg.mp
  rw [equilateralDisk_difference_slack]
  exact mul_nonneg (by positivity) (by linarith only [hpq])

/-- A centered triangle of unit corners supplies the orthonormal coordinates
`X = A + B = -C` and `Y = (A - B) / sqrt 3`. -/
theorem centeredUnitCorners_orthonormal (A B C : Fin 3 → ℝ)
    (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) (hC : C ⬝ᵥ C = 1) (hcenter : A + B + C = 0) :
    let X := A + B
    let Y := (Real.sqrt 3)⁻¹ • (A - B)
    X = -C ∧ X ⬝ᵥ X = 1 ∧ Y ⬝ᵥ Y = 1 ∧ X ⬝ᵥ Y = 0 := by
  have hXC : A + B = -C := eq_neg_of_add_eq_zero_left hcenter
  have hX : (A + B) ⬝ᵥ (A + B) = 1 := by rw [hXC, neg_dotProduct, dotProduct_neg, neg_neg, hC]
  have hAB : A ⬝ᵥ B = -(1 / 2 : ℝ) := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm B A, hA, hB] at hX
    linarith only [hX]
  have hDiff : (A - B) ⬝ᵥ (A - B) = 3 := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm B A, hA, hB, hAB]
    norm_num
  refine ⟨hXC, hX, ?_, ?_⟩
  · calc
      _ = (Real.sqrt 3)⁻¹ ^ 2 * ((A - B) ⬝ᵥ (A - B)) := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      _ = 1 := by rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hDiff]; norm_num
  · simp only [dotProduct_smul, smul_eq_mul, add_dotProduct, dotProduct_sub,
      dotProduct_comm B A, hA, hB, hAB]
    norm_num

private theorem axis_on_orthonormal_pair (e X Y : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hX : X ⬝ᵥ X = 1) (hY : Y ⬝ᵥ Y = 1) (hXY : X ⬝ᵥ Y = 0) :
    (e ⬝ᵥ X) ^ 2 + (e ⬝ᵥ Y) ^ 2 ≤ 1 := by
  have h := dot_self_nonneg (e - (e ⬝ᵥ X) • X - (e ⬝ᵥ Y) • Y)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm X e, dotProduct_comm Y e, dotProduct_comm Y X, he, hX, hY, hXY] at h
  nlinarith only [h]

/-- The signed difference of the first two disks in the triangle coordinates. -/
theorem equilateralDisk_difference_eq (e A B : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) :
    let p := e ⬝ᵥ (A + B)
    let q := e ⬝ᵥ ((Real.sqrt 3)⁻¹ • (A - B))
    projectedCornerDiskArea e A - projectedCornerDiskArea e B = -Real.pi * Real.sqrt 3 * p * q := by
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [projectedCornerDiskArea_eq_unit e A he hA, projectedCornerDiskArea_eq_unit e B he hB,
    dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  calc
    _ = -Real.pi * (e ⬝ᵥ A + e ⬝ᵥ B) * (e ⬝ᵥ A - e ⬝ᵥ B) *
          (Real.sqrt 3 * (Real.sqrt 3)⁻¹) := by rw [mul_inv_cancel₀ hs, mul_one]; ring
    _ = _ := by ring

/-- For centered unit corners, the third physical disk bounds the squared difference
of the first two physical disks. This holds for any unit rail in three dimensions. -/
theorem centeredEquilateralDisk_difference_sq_le (e A B C : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) (hC : C ⬝ᵥ C = 1)
    (hcenter : A + B + C = 0) :
    (projectedCornerDiskArea e A - projectedCornerDiskArea e B) ^ 2 ≤
      3 * projectedCornerDiskArea e C * (Real.pi - projectedCornerDiskArea e C) := by
  obtain ⟨_, hX, hY, hXY⟩ := centeredUnitCorners_orthonormal A B C hA hB hC hcenter
  have hpq := axis_on_orthonormal_pair e (A + B) ((Real.sqrt 3)⁻¹ • (A - B)) he hX hY hXY
  rw [equilateralDisk_difference_eq e A B he hA hB, projectedCornerDiskArea_eq_centered e A B C he hC hcenter]
  simpa only [dotProduct_add] using equilateralDisk_difference_sq_le_scalar hpq

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.projectedCornerDiskArea_eq_unit
#print axioms PrimeHorn.InnerPaint.projectedCornerDiskArea_eq_centered
#print axioms PrimeHorn.InnerPaint.axialHeightSquare_difference_sq_le_gram
#print axioms PrimeHorn.InnerPaint.projectedCornerDiskArea_difference_le_cross
#print axioms PrimeHorn.InnerPaint.centeredCornerDisk_difference_le_cross
#print axioms PrimeHorn.InnerPaint.equilateralDisk_difference_slack
#print axioms PrimeHorn.InnerPaint.equilateralDisk_difference_sq_le_scalar
#print axioms PrimeHorn.InnerPaint.centeredUnitCorners_orthonormal
#print axioms PrimeHorn.InnerPaint.equilateralDisk_difference_eq
#print axioms PrimeHorn.InnerPaint.centeredEquilateralDisk_difference_sq_le
