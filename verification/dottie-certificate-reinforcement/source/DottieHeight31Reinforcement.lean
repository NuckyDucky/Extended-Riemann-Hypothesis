import DottieReinforcementCore
import DedekindDiscriminant23ThirtyOneCount
import DirectAbelianScope

/-! The complete class-factor census and the actually linked quadratic result
supply weighted finite-sample certificates on every fitting right-hand disk.
The census allows zeros on the critical line; these disks lie strictly right of it. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Metric Set
open SuperZeta.StirlingCorrection

theorem discriminant23_quadratic_nonzero_right {w : ℂ}
    (hRight : 1 / 2 < w.re) (hOne : w.re < 1) :
    mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 := by
  have hLine := (dedekindZetaRH_iff_strip
    (mixedThetaContinuation_isDedekind (discriminant23QuadraticSubfield : Type))).mp
    linked_discriminant23_base
  intro hz
  exact (ne_of_gt hRight) (hLine w (by linarith only [hRight]) hOne hz)

theorem discriminant23_field_nonzero_right_through_thirty_one {w : ℂ}
    (hRight : 1 / 2 < w.re) (hOne : w.re < 1) (hHeight : |w.im| ≤ 31) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 := by
  have hZero := discriminant23_dedekind_zero_iff_base_or_character w
    (by linarith only [hRight]) hOne
  intro hz
  rcases hZero.mp hz with hBase | hCharacter
  · exact discriminant23_quadratic_nonzero_right hRight hOne hBase
  · exact (ne_of_gt hRight)
      (discriminant23_character_line_through_thirty_one
        (by linarith only [hRight]) hOne hHeight hCharacter)

/-- The quadratic certificate is supplied at every disk height by the linked
quadratic theorem; it is not restricted to the height-31 census. -/
noncomputable def discriminant23QuadraticWeightedCertificate (T : ℝ) (n : ℕ) :
    DottieRationalWeightedCertificate (discriminant23QuadraticSubfield : Type) T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero
      (discriminant23QuadraticSubfield : Type) T n (fun _ hw => by
        have hs := dottieScaledRightDisk_strip hw
        exact discriminant23_quadratic_nonzero_right hs.1 hs.2))

noncomputable def discriminant23ThirtyOneCertificate (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 31) :
    DottieRationalWeightedCertificate Discriminant23GaloisField T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero Discriminant23GaloisField T n
      (fun _ hw => by
        have hs := dottieScaledRightDisk_strip hw
        exact discriminant23_field_nonzero_right_through_thirty_one hs.1 hs.2
          ((reinforcement_dottie_abs_height_le hw).trans hFit)))

theorem discriminant23_thirty_one_certificate_valid (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 31) :
    IsDottieCompletedWeightedSampleCertificate Discriminant23GaloisField T n
      (dottieRationalWeight (dottieScaledRightCenter T n)
        (discriminant23ThirtyOneCertificate T n hFit).coefficients) :=
  (discriminant23ThirtyOneCertificate T n hFit).valid

theorem discriminant23_thirty_one_weighted_samples (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 31) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField T n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type) T n :=
  ⟨(discriminant23ThirtyOneCertificate T n hFit).hasSamples,
    (discriminant23QuadraticWeightedCertificate T n).hasSamples⟩

/-- This disk's upper edge has imaginary coordinate exactly 31. -/
noncomputable def discriminant23ThirtyOneBoundaryHeight (n : ℕ) : ℝ :=
  31 - dottieScaledRadius n + 1 / 512

theorem discriminant23_thirty_one_boundary_fit (n : ℕ) :
    |discriminant23ThirtyOneBoundaryHeight n - 1 / 512| + dottieScaledRadius n ≤ 31 := by
  have hr := reinforcement_dottie_radius_le n
  have hcenter : discriminant23ThirtyOneBoundaryHeight n - 1 / 512 =
      31 - dottieScaledRadius n := by
    unfold discriminant23ThirtyOneBoundaryHeight
    ring
  have hc : 0 ≤ 31 - dottieScaledRadius n := by linarith only [hr]
  rw [hcenter, abs_of_nonneg hc]
  linarith

noncomputable def discriminant23ThirtyOneBoundaryCertificate (n : ℕ) :
    DottieRationalWeightedCertificate Discriminant23GaloisField
      (discriminant23ThirtyOneBoundaryHeight n) n :=
  discriminant23ThirtyOneCertificate (discriminant23ThirtyOneBoundaryHeight n) n
    (discriminant23_thirty_one_boundary_fit n)

theorem discriminant23_thirty_one_boundary_weighted_samples (n : ℕ) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField
      (discriminant23ThirtyOneBoundaryHeight n) n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type)
        (discriminant23ThirtyOneBoundaryHeight n) n :=
  discriminant23_thirty_one_weighted_samples (discriminant23ThirtyOneBoundaryHeight n) n
    (discriminant23_thirty_one_boundary_fit n)

/-- The supplied certificate passes through the existing soundness theorem. -/
theorem discriminant23_thirty_one_boundary_nonzero_via_weighted_samples (n : ℕ)
    {w : ℂ}
    (hw : w ∈ closedBall
      (dottieScaledRightCenter (discriminant23ThirtyOneBoundaryHeight n) n)
      (dottieScaledRadius n)) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 :=
  (discriminant23ThirtyOneBoundaryCertificate n).nonzero hw

#check @discriminant23_quadratic_nonzero_right
#check @discriminant23_field_nonzero_right_through_thirty_one
#check @discriminant23QuadraticWeightedCertificate
#check @discriminant23ThirtyOneCertificate
#check @discriminant23_thirty_one_certificate_valid
#check @discriminant23_thirty_one_weighted_samples
#check @discriminant23ThirtyOneBoundaryCertificate
#check @discriminant23_thirty_one_boundary_weighted_samples
#check @discriminant23_thirty_one_boundary_nonzero_via_weighted_samples
#print axioms discriminant23_quadratic_nonzero_right
#print axioms discriminant23_field_nonzero_right_through_thirty_one
#print axioms discriminant23QuadraticWeightedCertificate
#print axioms discriminant23ThirtyOneCertificate
#print axioms discriminant23_thirty_one_certificate_valid
#print axioms discriminant23ThirtyOneBoundaryCertificate
#print axioms discriminant23_thirty_one_boundary_weighted_samples
#print axioms discriminant23_thirty_one_boundary_nonzero_via_weighted_samples

end FieldTarget

