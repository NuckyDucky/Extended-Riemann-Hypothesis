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

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.projectedCornerDiskArea_eq_unit
#print axioms PrimeHorn.InnerPaint.projectedCornerDiskArea_eq_centered
#print axioms PrimeHorn.InnerPaint.axialHeightSquare_difference_sq_le_gram
#print axioms PrimeHorn.InnerPaint.projectedCornerDiskArea_difference_le_cross
#print axioms PrimeHorn.InnerPaint.centeredCornerDisk_difference_le_cross
