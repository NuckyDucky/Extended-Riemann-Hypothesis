import DottieReinforcementCore
import DedekindDiscriminant23Height100StripBand

/-! Closed supplied height-100 results produce the existing weighted finite
sample certificates. No target nonvanishing assumption is an input. -/

namespace FieldTarget

open Complex Metric Set
open SuperZeta.StirlingCorrection

theorem discriminant23_height100_disk_nonzero_of_fit {T : ℝ} {n : ℕ}
    (hFit : (|T - 1 / 512 - 100| + dottieScaledRadius n) ^ 2 ≤ 5 / 64)
    {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 := by
  have hs := dottieScaledRightDisk_strip hw
  exact discriminant23_height100_ne_zero_strip_band
    (by linarith only [hs.1]) hs.2 (reinforcement_dottie_height100_band hFit hw)

noncomputable def discriminant23Height100CertificateOfFit (T : ℝ) (n : ℕ)
    (hFit : (|T - 1 / 512 - 100| + dottieScaledRadius n) ^ 2 ≤ 5 / 64) :
    DottieRationalWeightedCertificate Discriminant23GaloisField T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero Discriminant23GaloisField T n
      (fun _ hw => (discriminant23_height100_disk_nonzero_of_fit hFit hw).1))

noncomputable def discriminant23QuadraticHeight100CertificateOfFit (T : ℝ) (n : ℕ)
    (hFit : (|T - 1 / 512 - 100| + dottieScaledRadius n) ^ 2 ≤ 5 / 64) :
    DottieRationalWeightedCertificate (discriminant23QuadraticSubfield : Type) T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero
      (discriminant23QuadraticSubfield : Type) T n
      (fun _ hw => (discriminant23_height100_disk_nonzero_of_fit hFit hw).2.1))

theorem discriminant23_height100_weighted_samples_of_fit (T : ℝ) (n : ℕ)
    (hFit : (|T - 1 / 512 - 100| + dottieScaledRadius n) ^ 2 ≤ 5 / 64) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField T n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type) T n :=
  ⟨(discriminant23Height100CertificateOfFit T n hFit).hasSamples,
    (discriminant23QuadraticHeight100CertificateOfFit T n hFit).hasSamples⟩

/-- All depths are covered. The disk center has imaginary coordinate exactly 100. -/
noncomputable def discriminant23Height100Certificate (n : ℕ) :
    DottieRationalWeightedCertificate Discriminant23GaloisField (100 + 1 / 512) n :=
  discriminant23Height100CertificateOfFit (100 + 1 / 512) n
    (reinforcement_dottie_height100_fit n)

noncomputable def discriminant23QuadraticHeight100Certificate (n : ℕ) :
    DottieRationalWeightedCertificate (discriminant23QuadraticSubfield : Type)
      (100 + 1 / 512) n :=
  discriminant23QuadraticHeight100CertificateOfFit (100 + 1 / 512) n
    (reinforcement_dottie_height100_fit n)

theorem discriminant23_height100_certificate_valid (n : ℕ) :
    IsDottieCompletedWeightedSampleCertificate Discriminant23GaloisField
      (100 + 1 / 512) n
      (dottieRationalWeight (dottieScaledRightCenter (100 + 1 / 512) n)
        (discriminant23Height100Certificate n).coefficients) :=
  (discriminant23Height100Certificate n).valid

theorem discriminant23_height100_weighted_samples (n : ℕ) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField (100 + 1 / 512) n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type)
        (100 + 1 / 512) n :=
  ⟨(discriminant23Height100Certificate n).hasSamples,
    (discriminant23QuadraticHeight100Certificate n).hasSamples⟩

/-- The supplied certificate passes through the existing soundness theorem. -/
theorem discriminant23_height100_nonzero_via_weighted_samples (n : ℕ) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter (100 + 1 / 512) n)
      (dottieScaledRadius n)) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 :=
  (discriminant23Height100Certificate n).nonzero hw

#check @discriminant23_height100_disk_nonzero_of_fit
#check @discriminant23Height100CertificateOfFit
#check @discriminant23_height100_weighted_samples_of_fit
#check @discriminant23Height100Certificate
#check @discriminant23QuadraticHeight100Certificate
#check @discriminant23_height100_certificate_valid
#check @discriminant23_height100_weighted_samples
#check @discriminant23_height100_nonzero_via_weighted_samples
#print axioms discriminant23_height100_disk_nonzero_of_fit
#print axioms discriminant23Height100Certificate
#print axioms discriminant23QuadraticHeight100Certificate
#print axioms discriminant23_height100_certificate_valid
#print axioms discriminant23_height100_weighted_samples
#print axioms discriminant23_height100_nonzero_via_weighted_samples

end FieldTarget

