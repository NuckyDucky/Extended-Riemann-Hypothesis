import DottieReinforcementCore
import DedekindDiscriminant23DottieReading

/-!
Finite local certificates from the existing explicit signed bound.
The supplied bound is valid on the entire open strip at |Im w| ≤ 7/6.
These proofs do not invoke the linked Dirichlet or quadratic RH theorem.
The certificate coefficients are selected from proved finite existence;
this module does not evaluate a numerical coefficient table.
-/

namespace FieldTarget

open Complex Metric Set
open SuperZeta.StirlingCorrection

/-- The explicit negative signed reading excludes quadratic-base zeros on
the same low-height strip, without a global RH input. -/
theorem discriminant23_quadratic_ne_zero_to_seven_sixths {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) (him : |w.im| ≤ 7 / 6) :
    mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 := by
  intro hz
  have h := re_discriminant23_signed_base_le_on_wide_strip h0 h1 him
  rw [(mixedThetaSignedReading_zero_iff
    (discriminant23QuadraticSubfield : Type) w h0 h1).mpr hz, Complex.zero_re] at h
  norm_num at h

theorem discriminant23_low_height_disk_nonzero_of_fit {T : ℝ} {n : ℕ}
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 7 / 6)
    {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 := by
  have hs := dottieScaledRightDisk_strip hw
  have h0 : 0 < w.re := by linarith only [hs.1]
  have him := (reinforcement_dottie_abs_height_le hw).trans hFit
  exact ⟨discriminant23_dedekind_ne_zero_to_seven_sixths h0 hs.2 him,
    discriminant23_quadratic_ne_zero_to_seven_sixths h0 hs.2 him⟩

noncomputable def discriminant23LowHeightCertificateOfFit (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 7 / 6) :
    DottieRationalWeightedCertificate Discriminant23GaloisField T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero Discriminant23GaloisField T n
      (fun _ hw => (discriminant23_low_height_disk_nonzero_of_fit hFit hw).1))

noncomputable def discriminant23QuadraticLowHeightCertificateOfFit (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 7 / 6) :
    DottieRationalWeightedCertificate (discriminant23QuadraticSubfield : Type) T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero
      (discriminant23QuadraticSubfield : Type) T n
      (fun _ hw => (discriminant23_low_height_disk_nonzero_of_fit hFit hw).2))

theorem discriminant23_low_height_weighted_samples_of_fit (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 7 / 6) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField T n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type) T n :=
  ⟨(discriminant23LowHeightCertificateOfFit T n hFit).hasSamples,
    (discriminant23QuadraticLowHeightCertificateOfFit T n hFit).hasSamples⟩

/-- The closed disk reaches the upper height 7/6 and remains inside the
explicitly supplied low-height strip. -/
noncomputable def discriminant23LowBoundaryHeight (n : ℕ) : ℝ :=
  7 / 6 - dottieScaledRadius n + 1 / 512

theorem discriminant23_low_boundary_fit (n : ℕ) :
    |discriminant23LowBoundaryHeight n - 1 / 512| + dottieScaledRadius n ≤ 7 / 6 := by
  have hr := reinforcement_dottie_radius_le n
  have hn : 0 ≤ 7 / 6 - dottieScaledRadius n := by linarith only [hr]
  have he : discriminant23LowBoundaryHeight n - 1 / 512 =
      7 / 6 - dottieScaledRadius n := by
    unfold discriminant23LowBoundaryHeight
    ring
  rw [he, abs_of_nonneg hn]
  linarith

noncomputable def discriminant23LowBoundaryCertificate (n : ℕ) :
    DottieRationalWeightedCertificate Discriminant23GaloisField
      (discriminant23LowBoundaryHeight n) n :=
  discriminant23LowHeightCertificateOfFit (discriminant23LowBoundaryHeight n) n
    (discriminant23_low_boundary_fit n)

noncomputable def discriminant23QuadraticLowBoundaryCertificate (n : ℕ) :
    DottieRationalWeightedCertificate (discriminant23QuadraticSubfield : Type)
      (discriminant23LowBoundaryHeight n) n :=
  discriminant23QuadraticLowHeightCertificateOfFit (discriminant23LowBoundaryHeight n) n
    (discriminant23_low_boundary_fit n)

theorem discriminant23_low_boundary_weighted_samples (n : ℕ) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField
      (discriminant23LowBoundaryHeight n) n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type)
        (discriminant23LowBoundaryHeight n) n :=
  ⟨(discriminant23LowBoundaryCertificate n).hasSamples,
    (discriminant23QuadraticLowBoundaryCertificate n).hasSamples⟩

/-- Both new certificate objects are consumed by existing certificate soundness. -/
theorem discriminant23_low_boundary_nonzero_via_weighted_samples (n : ℕ) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter (discriminant23LowBoundaryHeight n) n)
      (dottieScaledRadius n)) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 :=
  ⟨(discriminant23LowBoundaryCertificate n).nonzero hw,
    (discriminant23QuadraticLowBoundaryCertificate n).nonzero hw⟩

#check @discriminant23_quadratic_ne_zero_to_seven_sixths
#check @discriminant23_low_height_disk_nonzero_of_fit
#check @discriminant23LowHeightCertificateOfFit
#check @discriminant23QuadraticLowHeightCertificateOfFit
#check @discriminant23_low_height_weighted_samples_of_fit
#check @discriminant23LowBoundaryHeight
#check @discriminant23_low_boundary_fit
#check @discriminant23LowBoundaryCertificate
#check @discriminant23QuadraticLowBoundaryCertificate
#check @discriminant23_low_boundary_weighted_samples
#check @discriminant23_low_boundary_nonzero_via_weighted_samples
#print axioms discriminant23_quadratic_ne_zero_to_seven_sixths
#print axioms discriminant23_low_height_disk_nonzero_of_fit
#print axioms discriminant23LowHeightCertificateOfFit
#print axioms discriminant23QuadraticLowHeightCertificateOfFit
#print axioms discriminant23_low_height_weighted_samples_of_fit
#print axioms discriminant23LowBoundaryHeight
#print axioms discriminant23_low_boundary_fit
#print axioms discriminant23LowBoundaryCertificate
#print axioms discriminant23QuadraticLowBoundaryCertificate
#print axioms discriminant23_low_boundary_weighted_samples
#print axioms discriminant23_low_boundary_nonzero_via_weighted_samples

end FieldTarget
