import DottieMarkedHeight
import ArchivedQuarticZeroTransport

namespace QuarticModel

open Complex Set SuperZeta.StirlingCorrection
open scoped ComplexConjugate

/-- The inverse height selects a closed disk. A signed boundary family on
those disks gives a signed value and its reflected value at the input. -/
theorem archivedGaussianFactor_of_signed_height_family
    (S : ℝ → ℝ) (H : ℝ → ℂ → ℂ)
    (hFamily : ∀ T ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8),
      0 < S T ∧
      (∀ z ∈ Metric.sphere (archivedRightCenter T) (31 / 2048),
        (H T z).im ≤ -(190 * ((z.re - 1 / 2) * S T))) ∧
      (∀ z ∈ Metric.sphere (archivedRightCenter T) (31 / 2048),
        (archivedMellin z - H T z).im ≤ 189 * ((z.re - 1 / 2) * S T)))
    {w : ℂ}
    (hre : w.re ∈ Icc (1 / 2 + 1 / 2048) (1 / 2 + 63 / 2048))
    (him : w.im + 1 / 512 ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8)) :
    (archivedMellin w).im ≤ -(S (w.im + 1 / 512) / 2048) ∧
      S (w.im + 1 / 512) / 2048 ≤ (archivedMellin (1 - conj w)).im ∧
      archivedGaussianFactor w ≠ 0 := by
  obtain ⟨x, _, _, hx, hw⟩ := (dottie_height_covers_witness_band hre him).exists
  rw [hx] at hw
  obtain ⟨hS, hh, ht⟩ := hFamily (w.im + 1 / 512) him
  exact archivedRightDisk_exclusion_of_remainder hS (H (w.im + 1 / 512)) hh ht hw

/-- If the selected boundary family handles the Gaussian factor, the two
cofactor readings finish the quartic at the very same complex point. -/
theorem archivedQuarticZeta_ne_zero_of_signed_height_family
    (S : ℝ → ℝ) (H : ℝ → ℂ → ℂ)
    (hFamily : ∀ T ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8),
      0 < S T ∧
      (∀ z ∈ Metric.sphere (archivedRightCenter T) (31 / 2048),
        (H T z).im ≤ -(190 * ((z.re - 1 / 2) * S T))) ∧
      (∀ z ∈ Metric.sphere (archivedRightCenter T) (31 / 2048),
        (archivedMellin z - H T z).im ≤ 189 * ((z.re - 1 / 2) * S T)))
    {w : ℂ}
    (hre : w.re ∈ Icc (1 / 2 + 1 / 2048) (1 / 2 + 63 / 2048))
    (him : w.im + 1 / 512 ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8))
    (hR : riemannZeta w ≠ 0) (hB : FieldCoefficientTransfer.chi4.LFunction w ≠ 0) :
    archivedQuarticZeta w ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero hR hB)
    (archivedGaussianFactor_of_signed_height_family S H hFamily hre him).2.2

#check @archivedQuarticZeta_ne_zero_of_signed_height_family
#print axioms archivedGaussianFactor_of_signed_height_family
#print axioms archivedQuarticZeta_ne_zero_of_signed_height_family

end QuarticModel
