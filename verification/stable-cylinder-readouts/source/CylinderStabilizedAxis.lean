import CylinderQuaternionCorners
import PrimeHornCoordinates

/-! The unoriented normal records the sign of a Frobenius step. The real
horn coordinates separately describe what disappears in the end-on view. -/
namespace FieldTarget.CylinderWindows

open PrimeHorn
open scoped NumberField Quaternion

private instance : DecidableEq (Quaternion ℤ) := fun a b =>
  decidable_of_iff (Quaternion.equivProd ℤ a = Quaternion.equivProd ℤ b)
    (Quaternion.equivProd ℤ).injective.eq_iff

def normalMark : Quaternion ℤ := axisI + axisJ - axisK

/-- The normal has squared length three and is orthogonal to each pure corner. -/
theorem normal_geometry :
    normalMark ^ 2 = -3 ∧ ∀ t, normalMark * cornerMark t + cornerMark t * normalMark = 0 := by
  decide +kernel

/-- The reference horn fixes A in its swap. Among the six integral words
that transposition is word five, up to a scalar. The turn is about −N. -/
theorem horn_reference_generators :
    turnQuat = 1 - normalMark ∧ cornerWord 5 = (-4 : Quaternion ℤ) * cornerMark 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem word_preserves_normal_line :
    ∀ (g : TrianglePose) (w : Fin 6), realizesSlots w g →
      (cornerWord w * normalMark =
        (if Equiv.Perm.sign g = 1 then normalMark else -normalMark) * cornerWord w) ∧
      (cornerWord w * normalMark = normalMark * cornerWord w ↔ Equiv.Perm.sign g = 1) := by
  decide +kernel

/-- For an actual unramified prime of the sextic this observation is exactly
the residue-degree-one test in the quadratic subfield. -/
theorem normal_reads_quadratic_splitting (P : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) (w : Fin 6) (hw : realizesSlots w (sexticStep P p)) :
    cornerWord w * normalMark = normalMark * cornerWord w ↔
      (P p hp).lower.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
  ((word_preserves_normal_line _ _ hw).2).trans (actual_step_even_iff_residue_degree_one P hp h23)

/-- The unique integral word for the actual Frobenius, with the label choices
held fixed through successive primes. -/
noncomputable def sexticQuaternionWord (P : PlaceChoices) (p : ℕ) : Fin 6 :=
  (unique_word_for_slots.2 (sexticStep P p)).choose

def normalPreserved (w : Fin 6) : Prop := cornerWord w * normalMark = normalMark * cornerWord w

instance (w : Fin 6) : Decidable (normalPreserved w) :=
  inferInstanceAs (Decidable (cornerWord w * normalMark = normalMark * cornerWord w))

/-- Count the log weight of actual sextic primes using two observations on
the same path: whether the normal is preserved and whether one corner moves. -/
theorem shell_from_normal_and_corner (P : PlaceChoices) (i : Fin 3) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 23) :
    (∑ p ∈ s, discriminant23PrimeLogWeight p) =
      3 * (∑ p ∈ s, if normalPreserved (sexticQuaternionWord P p) ∧
        cornerMark (orderedPose (sexticStep P) (p+1) i) ≠
          cornerMark (orderedPose (sexticStep P) p i) then Real.log p else 0) -
      2 * (∑ p ∈ s, if normalPreserved (sexticQuaternionWord P p) then Real.log p else 0) := by
  have h (p : ℕ) : normalPreserved (sexticQuaternionWord P p) ↔
      Equiv.Perm.sign (sexticStep P p) = 1 :=
    (word_preserves_normal_line _ _ (unique_word_for_slots.2 (sexticStep P p)).choose_spec.1).2
  simpa only [h] using shell_from_one_quaternion_mark P i s hs

/-- The scalar part vanishes all the way through the rotation of a pure corner. -/
theorem corner_scalar_vanishes (u q : ℍ[ℝ]) (hu : Quaternion.normSq u = 1) (hq : q.re = 0) :
    (paint u q).re = 0 := by
  have h (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by simp only [Quaternion.re_mul]; ring
  unfold paint
  rw [h (u * q) (star u), ← mul_assoc, Quaternion.star_mul_self, hu]
  simpa using hq

/-- The ratio of the current unit normal to its starting direction is a
unit complex phase in the 1,j plane during the horn's reference swap. -/
theorem normal_ratio_during_swap (θ : ℝ) :
    paint (swapRotor θ) (axisI : ℍ[ℝ]) * (-axisI) =
      (⟨Real.cos θ, 0, Real.sin θ, 0⟩ : ℍ[ℝ]) := by
  have hc := Real.cos_two_mul (θ / 2)
  have hs := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hc hs
  have hunit := Real.sin_sq_add_cos_sq (θ / 2)
  apply Quaternion.ext
  all_goals simp [paint, swapRotor, axisI]
  all_goals nlinarith

theorem normal_ratio_at_half_swap :
    paint (swapRotor (Real.pi / 2)) (axisI : ℍ[ℝ]) * (-axisI) = axisJ := by
  rw [normal_ratio_during_swap, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rfl

/-- The complex coordinate vanishes precisely when the corner is on the rail. -/
theorem rail_contact_iff (q : ℍ[ℝ]) :
    radialSq q = 0 ↔ transverseCoordinate q = 0 := by
  have h : radialSq q = Complex.normSq (transverseCoordinate q) := by
    simp [radialSq, transverseCoordinate, Complex.normSq_apply, pow_two]
  rw [h, Complex.normSq_eq_zero]

/-- The reference swap has equal transverse readings at half-time and opposite
axial leads. These are complete quaternion values in the widget's rail frame. -/
theorem swap_midpoint_coordinates :
    paint (swapRotor (Real.pi / 2)) cornerB = (⟨0, Real.sqrt 3 / 2, -(1 / 2), 0⟩ : ℍ[ℝ]) ∧
    paint (swapRotor (Real.pi / 2)) cornerC = (⟨0, -(Real.sqrt 3 / 2), -(1 / 2), 0⟩ : ℍ[ℝ]) := by
  have ht : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  constructor <;> apply Quaternion.ext
  all_goals simp [paint, swapRotor, cornerB, cornerC, ht, Real.cos_pi_div_four, Real.sin_pi_div_four]
  all_goals ring_nf
  all_goals norm_num
  all_goals ring

theorem swinging_radius_lower (θ : ℝ) (q : ℍ[ℝ]) (hp : q.re = 0)
    (hu : Quaternion.normSq q = 1) (hi : q.imI = 0) (hk : q.imK ^ 2 = 3 / 4) :
    1 / 4 ≤ radialSq (paint (swapRotor θ) q) := by
  rw [swap_radiusSq_of_off_axis θ q hp hu hi hk]
  linarith [Real.neg_one_le_cos (2 * θ)]

#print axioms normal_geometry
#print axioms horn_reference_generators
#print axioms word_preserves_normal_line
#print axioms normal_reads_quadratic_splitting
#print axioms shell_from_normal_and_corner
#print axioms corner_scalar_vanishes
#print axioms normal_ratio_during_swap
#print axioms normal_ratio_at_half_swap
#print axioms rail_contact_iff
#print axioms swap_midpoint_coordinates
#print axioms swinging_radius_lower

end FieldTarget.CylinderWindows
