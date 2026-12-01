import PrimeHorn
import PrimeHornFrobenius
import Mathlib.Basic.Complex.Basic

/-! The prime horn records a signed coordinate along the rail and a complex
projection transverse to it. These identities use the widget's unit triangle. -/

namespace PrimeHorn

open scoped Quaternion

noncomputable section

/-- Look down the quaternion `i` axis, with `j` and `k` as the two coordinates. -/
def transverseCoordinate (q : ℍ[ℝ]) : ℂ :=
  ⟨q.imJ, q.imK⟩

/-- Position on the number line after placing the horn's center at the cutoff. -/
def railPosition (scale cutoff : ℝ) (corner : ℍ[ℝ]) : ℝ :=
  cutoff + scale * corner.imI

def cornerA : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def cornerB : ℍ[ℝ] := ⟨0, 0, -(1 / 2), Real.sqrt 3 / 2⟩
def cornerC : ℍ[ℝ] := ⟨0, 0, -(1 / 2), -(Real.sqrt 3 / 2)⟩

private theorem widget_corners_centered : cornerA + cornerB + cornerC = 0 := by
  ext <;> norm_num [cornerA, cornerB, cornerC]

private theorem painted_triangle_centered (rotor : ℍ[ℝ]) :
    paint rotor cornerA + paint rotor cornerB + paint rotor cornerC = 0 := by
  calc
    _ = paint rotor (cornerA + cornerB + cornerC) := by simp [paint, add_mul, mul_add]
    _ = 0 := by simp [widget_corners_centered, paint]

/-- The two coplanar readings determine the third transverse reading. -/
theorem widget_transverse_third (rotor : ℍ[ℝ]) :
    transverseCoordinate (paint rotor cornerC) =
      -(transverseCoordinate (paint rotor cornerA) + transverseCoordinate (paint rotor cornerB)) := by
  have h := painted_triangle_centered rotor
  have hj := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have hk := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [Quaternion.imJ_add, Quaternion.imJ_zero] at hj
  simp only [Quaternion.imK_add, Quaternion.imK_zero] at hk
  apply Complex.ext <;>
    simp only [transverseCoordinate, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im] <;>
    linarith

/-- The three absolute rail positions recover the cutoff for every pose. -/
theorem widget_cutoff_from_rail_positions (rotor : ℍ[ℝ]) (scale cutoff : ℝ) :
    (railPosition scale cutoff (paint rotor cornerA) +
      railPosition scale cutoff (paint rotor cornerB) +
      railPosition scale cutoff (paint rotor cornerC)) / 3 = cutoff := by
  have hi := congrArg (fun q : ℍ[ℝ] => q.imI) (painted_triangle_centered rotor)
  simp only [Quaternion.imI_add, Quaternion.imI_zero] at hi
  unfold railPosition
  linear_combination (scale / 3) * hi

/-- The two nonhinge slots of a swap are equally far ahead and behind.
The slots at the start of the swap determine which label has each reading. -/
theorem widget_swap_rail_positions (scale cutoff angle : ℝ) :
    let delta := scale * (Real.sqrt 3 / 2) * Real.sin angle
    (railPosition scale cutoff (paint (swapRotor angle) cornerA),
      railPosition scale cutoff (paint (swapRotor angle) cornerB),
      railPosition scale cutoff (paint (swapRotor angle) cornerC)) =
      (cutoff, cutoff + delta, cutoff - delta) := by
  dsimp only
  unfold railPosition
  rw [swap_axial angle cornerA rfl, swap_axial angle cornerB rfl, swap_axial angle cornerC rfl]
  simp only [cornerA, cornerB, cornerC, zero_mul, mul_zero, add_zero, mul_neg, neg_mul, sub_eq_add_neg]
  simp only [mul_assoc]

/-- The view down the rail agrees in the two reflected swap poses.
Their signed lead coordinates are opposites. -/
theorem swap_reflection_transverse (angle : ℝ) (corner : ℍ[ℝ]) (hI : corner.imI = 0) :
    transverseCoordinate (paint (swapRotor (-angle)) corner) =
      transverseCoordinate (paint (swapRotor angle) corner) ∧
    (paint (swapRotor (-angle)) corner).imI = -(paint (swapRotor angle) corner).imI := by
  constructor
  · apply Complex.ext
    all_goals simp [transverseCoordinate, paint, swapRotor, neg_div, Real.cos_neg, Real.sin_neg, hI]
    all_goals ring
  · rw [swap_axial _ _ hI, swap_axial _ _ hI, Real.sin_neg, mul_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- At 67 the display has one rate across the whole swap cell, and B is its hinge. -/
theorem widget_swap_67_cell :
    (railCells 59 101).filter (fun cell => cell.1 == 67) = [(67, 64, 69)] ∧
      cubicMove 67 = .swap ∧ slotsBefore 67 = [1, 0, 2] ∧
      (events 59 101).filter (fun n => decide (64 < n ∧ n < 69)) = [] := by
  decide +kernel

/-- At the midpoint of the 67 cell, the signed positions in label order. -/
theorem widget_swap_67_midpoint (rate : ℝ) (hrate : 0 < rate) :
    let angle := angleAt 64 0 (Real.pi * rate / (rate * (69 - 64))) (133 / 2)
    let d : ℝ := (425 / 37) * (Real.sqrt 3 / 2)
    (railPosition (425 / 37) (133 / 2) (paint (swapRotor angle) cornerB),
      railPosition (425 / 37) (133 / 2) (paint (swapRotor angle) cornerA),
      railPosition (425 / 37) (133 / 2) (paint (swapRotor angle) cornerC)) =
        (133 / 2 + d, 133 / 2, 133 / 2 - d) := by
  have hangle : angleAt 64 0 (Real.pi * rate / (rate * (69 - 64))) (133 / 2) =
      Real.pi / 2 := by
    unfold angleAt
    field_simp [hrate.ne']
    ring
  dsimp only
  rw [hangle]
  have hp := widget_swap_rail_positions (425 / 37) (133 / 2) (Real.pi / 2)
  simpa only [Real.sin_pi_div_two, mul_one] using
    congrArg (fun t : ℝ × ℝ × ℝ => (t.2.1, t.1, t.2.2)) hp

/-- Halfway through the swap, the hinge has a unit disk and the off-axis
corner C has one quarter of its area. -/
theorem half_swap_squared_radii :
    radialSq (paint (swapRotor (Real.pi / 2)) cornerA) = 1 ∧
      radialSq (paint (swapRotor (Real.pi / 2)) cornerC) = 1 / 4 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hAunit : Quaternion.normSq cornerA = 1 := by
    norm_num [Quaternion.normSq_def', cornerA]
  have hCunit : Quaternion.normSq cornerC = 1 := by
    simp [Quaternion.normSq_def', cornerC]
    all_goals nlinarith
  have hCoff : cornerC.imK ^ 2 = 3 / 4 := by
    change (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4
    nlinarith
  constructor
  · have hA := paint_radius_axial _ _ (swapRotor_normSq (Real.pi / 2)) rfl hAunit
    rw [swap_axial (Real.pi / 2) cornerA rfl] at hA
    simpa [cornerA] using hA
  · have hC := swap_radiusSq_of_off_axis (Real.pi / 2) cornerC rfl hCunit rfl hCoff
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi] at hC
    norm_num at hC
    exact hC

/-- A half turn around C fixes C as a vector and exchanges the other two. -/
theorem turn_about_c_swaps_a_and_b :
    paint cornerC cornerC = cornerC ∧
    paint cornerC cornerA = cornerB ∧ paint cornerC cornerB = cornerA ∧ cornerA ≠ cornerB := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube := congrArg (fun t : ℝ => t * Real.sqrt 3) hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext
    all_goals norm_num [paint, cornerA, cornerB, cornerC]
    all_goals nlinarith
  · ext
    all_goals norm_num [paint, cornerA, cornerB, cornerC]
    all_goals nlinarith
  · ext
    all_goals norm_num [paint, cornerA, cornerB, cornerC]
    all_goals nlinarith
  · intro h
    have hj := congrArg (fun q : ℍ[ℝ] => q.imJ) h
    norm_num [cornerA, cornerB] at hj

/-- The first complex slot stores C and the second stores the difference
A - B. The centered relation gives the inverse. -/
theorem centered_quaternion_recovers_corners {a b c : ℂ} (h : a + b + c = 0) :
    let q : ℍ[ℝ] := ⟨c.re, c.im, (a - b).re, (a - b).im⟩
    let first : ℂ := ⟨q.re, q.imI⟩
    let diff := transverseCoordinate q
    ((diff - first) / 2, (-diff - first) / 2, first) = (a, b, c) := by
  have ha : (a - b - c) / 2 = a := by linear_combination -(1 / 2 : ℂ) * h
  have hb : (-(a - b) - c) / 2 = b := by linear_combination -(1 / 2 : ℂ) * h
  change ( (a - b - c) / 2, (-(a - b) - c) / 2, c) = (a, b, c)
  rw [ha, hb]

/-- The swap of A and B negates their difference. Quaternion conjugation
by the unit in the first complex plane implements that operation. -/
theorem centered_quaternion_swap (c d : ℂ) :
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    paint i ⟨c.re, c.im, d.re, d.im⟩ = ⟨c.re, c.im, -d.re, -d.im⟩ := by
  ext <;> simp [paint]

/-- If the readings are real, C and the normalized difference form a
single complex reading. The factor sqrt(3)/3 equals 1/sqrt(3). -/
def scalarPhase (a b c : ℝ) : ℂ :=
  ⟨c, (Real.sqrt 3 / 3) * (a - b)⟩

theorem scalar_phase_cycle {a b c : ℝ} (h : a + b + c = 0) :
    scalarPhase c a b = (⟨-(1 / 2), Real.sqrt 3 / 2⟩ : ℂ) * scalarPhase a b c := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsa := congrArg (fun t : ℝ => t * a) hs
  have hsb := congrArg (fun t : ℝ => t * b) hs
  have hsum := congrArg (fun t : ℝ => Real.sqrt 3 * t) h
  apply Complex.ext
  · simp [scalarPhase, Complex.mul_re]
    nlinarith
  · simp [scalarPhase, Complex.mul_im]
    nlinarith

end

end PrimeHorn

#print axioms PrimeHorn.widget_transverse_third
#print axioms PrimeHorn.widget_cutoff_from_rail_positions
#print axioms PrimeHorn.widget_swap_rail_positions
#print axioms PrimeHorn.swap_reflection_transverse
#print axioms PrimeHorn.widget_swap_67_cell
#print axioms PrimeHorn.widget_swap_67_midpoint
#print axioms PrimeHorn.half_swap_squared_radii
#print axioms PrimeHorn.turn_about_c_swaps_a_and_b
#print axioms PrimeHorn.centered_quaternion_recovers_corners
#print axioms PrimeHorn.centered_quaternion_swap
#print axioms PrimeHorn.scalar_phase_cycle
