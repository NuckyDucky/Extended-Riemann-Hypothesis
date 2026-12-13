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

/-- The oriented unit normal of the centered unit equilateral triangle. -/
def equilateralFaceNormal (A B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (A + B) ⨯₃ ((Real.sqrt 3)⁻¹ • (A - B))

/-- The sum of the three actual disk areas in terms of the two in-plane rail components. -/
theorem centeredEquilateralDisk_sum_eq_inPlane (e A B C : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) (hC : C ⬝ᵥ C = 1)
    (hcenter : A + B + C = 0) :
    let p := e ⬝ᵥ (A + B)
    let q := e ⬝ᵥ ((Real.sqrt 3)⁻¹ • (A - B))
    projectedCornerDiskArea e A + projectedCornerDiskArea e B + projectedCornerDiskArea e C =
      3 * Real.pi - (3 * Real.pi / 2) * (p ^ 2 + q ^ 2) := by
  have hq : (e ⬝ᵥ ((Real.sqrt 3)⁻¹ • (A - B))) ^ 2 = (e ⬝ᵥ A - e ⬝ᵥ B) ^ 2 / 3 := by
    simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  dsimp only
  rw [projectedCornerDiskArea_eq_unit e A he hA, projectedCornerDiskArea_eq_unit e B he hB,
    projectedCornerDiskArea_eq_centered e A B C he hC hcenter, hq, dotProduct_add]
  ring

private theorem axis_normal_sq_add_plane_sq (e X Y : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hX : X ⬝ᵥ X = 1) (hY : Y ⬝ᵥ Y = 1) (hXY : X ⬝ᵥ Y = 0) :
    (e ⬝ᵥ X) ^ 2 + (e ⬝ᵥ Y) ^ 2 + (e ⬝ᵥ X ⨯₃ Y) ^ 2 = 1 := by
  let n := X ⨯₃ Y
  have hNorm : n ⬝ᵥ n = 1 := by
    simp only [n, cross_dot_cross, hX, hY, hXY, one_mul, zero_mul, sub_zero]
  have hCross : e ⨯₃ n = (e ⬝ᵥ Y) • X - (e ⬝ᵥ X) • Y := by
    simp only [n, cross_cross_eq_smul_sub_smul', dotProduct_comm X e]
  have hPlane : e ⨯₃ n ⬝ᵥ e ⨯₃ n = (e ⬝ᵥ X) ^ 2 + (e ⬝ᵥ Y) ^ 2 := by
    rw [hCross]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm Y X, hX, hY, hXY]
    ring
  have hNormal : e ⨯₃ n ⬝ᵥ e ⨯₃ n = 1 - (e ⬝ᵥ n) ^ 2 := by
    rw [cross_dot_cross, he, hNorm, one_mul, dotProduct_comm n e, ← pow_two]
  change (e ⬝ᵥ X) ^ 2 + (e ⬝ᵥ Y) ^ 2 + (e ⬝ᵥ n) ^ 2 = 1
  rw [← hPlane, hNormal]
  ring

/-- The total disk area depends only on the squared rail projection onto the face normal. -/
theorem centeredEquilateralDisk_sum_eq_normalTilt (e A B C : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) (hC : C ⬝ᵥ C = 1)
    (hcenter : A + B + C = 0) :
    projectedCornerDiskArea e A + projectedCornerDiskArea e B + projectedCornerDiskArea e C =
      (3 * Real.pi / 2) * (1 + (e ⬝ᵥ equilateralFaceNormal A B) ^ 2) := by
  obtain ⟨_, hX, hY, hXY⟩ := centeredUnitCorners_orthonormal A B C hA hB hC hcenter
  have h := axis_normal_sq_add_plane_sq e (A + B) ((Real.sqrt 3)⁻¹ • (A - B)) he hX hY hXY
  have hpq : (e ⬝ᵥ (A + B)) ^ 2 + (e ⬝ᵥ ((Real.sqrt 3)⁻¹ • (A - B))) ^ 2 =
      1 - (e ⬝ᵥ equilateralFaceNormal A B) ^ 2 := by
    unfold equilateralFaceNormal
    linarith only [h]
  rw [centeredEquilateralDisk_sum_eq_inPlane e A B C he hA hB hC hcenter, hpq]
  ring

/-- Two centered frames with equal squared face-normal tilt have equal total disk area. -/
theorem centeredEquilateralDisk_sums_eq_of_equal_normalTilt (e A B C A' B' C' : Fin 3 → ℝ)
    (he : e ⬝ᵥ e = 1)
    (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) (hC : C ⬝ᵥ C = 1) (hcenter : A + B + C = 0)
    (hA' : A' ⬝ᵥ A' = 1) (hB' : B' ⬝ᵥ B' = 1) (hC' : C' ⬝ᵥ C' = 1)
    (hcenter' : A' + B' + C' = 0)
    (htilt : (e ⬝ᵥ equilateralFaceNormal A B) ^ 2 = (e ⬝ᵥ equilateralFaceNormal A' B') ^ 2) :
    projectedCornerDiskArea e A + projectedCornerDiskArea e B + projectedCornerDiskArea e C =
      projectedCornerDiskArea e A' + projectedCornerDiskArea e B' + projectedCornerDiskArea e C' := by
  rw [centeredEquilateralDisk_sum_eq_normalTilt e A B C he hA hB hC hcenter,
    centeredEquilateralDisk_sum_eq_normalTilt e A' B' C' he hA' hB' hC' hcenter', htilt]

/-- The cubic easing used on a swap window. -/
def cylinderSmoothstep (t : ℝ) : ℝ := t ^ 2 * (3 - 2 * t)

theorem cylinderSmoothstep_complement (t : ℝ) :
    cylinderSmoothstep (1 - t) = 1 - cylinderSmoothstep t := by
  unfold cylinderSmoothstep
  ring

theorem complementarySwap_cos_sq (s : ℝ) :
    Real.cos (Real.pi * s) ^ 2 = Real.cos (Real.pi * (1 - s)) ^ 2 := by
  rw [mul_sub, mul_one, Real.cos_pi_sub, neg_sq]

/-- A rotation about the fixed rail `i = (1, 0, 0)`. -/
def cylinderRailRotation (φ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, Real.cos φ * v 1 - Real.sin φ * v 2, Real.sin φ * v 1 + Real.cos φ * v 2]

/-- A rotation with swap angle `θ` about the transverse axis `j = (0, 1, 0)`. -/
def cylinderTransverseRotation (θ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * v 0 + Real.sin θ * v 2, v 1, -Real.sin θ * v 0 + Real.cos θ * v 2]

private theorem cylinder_axial_dot (v : Fin 3 → ℝ) :
    (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ v = v 0 := by
  simp [vecHead]

/-- From either axial normal `±i`, the squared rail projection during a swap
is `cos θ ^ 2`, with or without an overlapping rail turn in either order. -/
theorem transverseSwap_normalTilt_sq_in_both_orders (θ φ sign : ℝ) (hsign : sign ^ 2 = 1) :
    let rail : Fin 3 → ℝ := ![1, 0, 0]
    let init : Fin 3 → ℝ := ![sign, 0, 0]
    (rail ⬝ᵥ cylinderTransverseRotation θ init) ^ 2 = Real.cos θ ^ 2 ∧
    (rail ⬝ᵥ cylinderRailRotation φ (cylinderTransverseRotation θ init)) ^ 2 = Real.cos θ ^ 2 ∧
    (rail ⬝ᵥ cylinderTransverseRotation θ (cylinderRailRotation φ init)) ^ 2 = Real.cos θ ^ 2 := by
  have hfixed : cylinderRailRotation φ (![sign, 0, 0] : Fin 3 → ℝ) = ![sign, 0, 0] := by
    ext i
    fin_cases i <;> simp [cylinderRailRotation]
  have haxial (v : Fin 3 → ℝ) : (cylinderRailRotation φ v) 0 = v 0 := by
    simp [cylinderRailRotation]
  have hswap : (cylinderTransverseRotation θ (![sign, 0, 0] : Fin 3 → ℝ) 0) ^ 2 =
      Real.cos θ ^ 2 := by
    simp [cylinderTransverseRotation, mul_pow, hsign]
  simp only [cylinder_axial_dot, haxial, hfixed, hswap, and_self]

/-- The two orders of an overlapping rail turn and swap give equal squared tilt
at complementary eased times, even for different rail angles and initial normal signs. -/
theorem complementaryEasedSwaps_equal_normalTilt (t φ ψ sign sign' : ℝ)
    (hsign : sign ^ 2 = 1) (hsign' : sign' ^ 2 = 1) :
    let rail : Fin 3 → ℝ := ![1, 0, 0]
    let init : Fin 3 → ℝ := ![sign, 0, 0]
    let init' : Fin 3 → ℝ := ![sign', 0, 0]
    (rail ⬝ᵥ cylinderRailRotation φ (cylinderTransverseRotation (Real.pi * cylinderSmoothstep t) init)) ^ 2 =
      (rail ⬝ᵥ cylinderTransverseRotation (Real.pi * cylinderSmoothstep (1 - t))
        (cylinderRailRotation ψ init')) ^ 2 := by
  dsimp only
  rw [(transverseSwap_normalTilt_sq_in_both_orders _ φ sign hsign).2.1,
    (transverseSwap_normalTilt_sq_in_both_orders _ ψ sign' hsign').2.2, cylinderSmoothstep_complement]
  exact complementarySwap_cos_sq (cylinderSmoothstep t)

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
#print axioms PrimeHorn.InnerPaint.centeredEquilateralDisk_sum_eq_inPlane
#print axioms PrimeHorn.InnerPaint.centeredEquilateralDisk_sum_eq_normalTilt
#print axioms PrimeHorn.InnerPaint.centeredEquilateralDisk_sums_eq_of_equal_normalTilt
#print axioms PrimeHorn.InnerPaint.cylinderSmoothstep_complement
#print axioms PrimeHorn.InnerPaint.complementarySwap_cos_sq
#print axioms PrimeHorn.InnerPaint.transverseSwap_normalTilt_sq_in_both_orders
#print axioms PrimeHorn.InnerPaint.complementaryEasedSwaps_equal_normalTilt
