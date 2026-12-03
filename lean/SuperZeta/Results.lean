import SuperZeta.Dottie
import SuperZeta.UnitSpectrum
import SuperZeta.SpecialValues
import SuperZeta.CorrectionKernel
import SuperZeta.CorrectionHighBand
import SuperZeta.MellinKernelSeries
import SuperZeta.MellinDottieRecovery
import SuperZeta.MellinRootPeeling
import SuperZeta.PrimeCylinderMellin
import SuperZeta.MellinCylinderShell
import SuperZeta.MellinAdaptiveMarks
import SuperZeta.QuarterLine.QuarterOriginalUnivalent
import SuperZeta.QuarterLine.QuarterReflectedReadings
import SuperZeta.Oriented.SpectralInverse
import SuperZeta.GaussianSpectralTransfer
import SuperZeta.CapRecovery.HiddenLift

/-! # Core Super Zeta results

This file groups entry points for the spectral and ordered-iteration proofs. Each
`#check` displays the existing statement with its domain and hypotheses.
-/

/-! ## The Dottie fixed pair and fold -/
#check SuperZeta.Dottie.existsUnique_dottie
#check SuperZeta.Dottie.dottie_fixed_multiplier
#check SuperZeta.Dottie.stationary_iff_dottie
#check SuperZeta.Dottie.dottie_curvature_neg

/-! ## Squared roots, the determinant, and the exact relative Mellin term -/
#check SuperZeta.UnitSpectrum.determinant_product
#check SuperZeta.UnitSpectrum.root_hasSum
#check SuperZeta.Reference.entireCorrection_differentiable
#check SuperZeta.Reference.entireCorrection_succ
#check SuperZeta.Reference.regularized_determinant
#check SuperZeta.CorrectionKernel.real_positive
#check SuperZeta.CorrectionKernel.entire_conj
#check SuperZeta.MellinKernelSeries.kernel_tail
#check SuperZeta.CorrectionHighBand.reference_bound
#check SuperZeta.CorrectionHighBand.relative_error
#check SuperZeta.CorrectionHighBand.nonzero
#check SuperZeta.CorrectionHighBand.quotient_eq_one_iff_riemann_zero
#check SuperZeta.UnitSpectrum.equality_iff_riemann_zero
#check SuperZeta.UnitSpectrum.difference_order

/-! ## Recovering the fold and the complex spire roots from the Mellin function -/
#check SuperZeta.MellinDottieRecovery.integer_enclosure
#check SuperZeta.MellinRootPeeling.relative_error_bound
#check SuperZeta.MellinRootPeeling.residual_shift_limit
#check SuperZeta.MellinRootPeeling.recover_from_mellin_alone

/-! ## Finite prime-cylinder volumes at the corresponding spectral input -/
#check SuperZeta.PrimeCylinderMellin.cell_closed
#check SuperZeta.PrimeCylinderMellin.zero_height
#check SuperZeta.PrimeCylinderMellin.finite_prime_transform
#check SuperZeta.MellinCylinderRotation.measured_shift
#check SuperZeta.MellinCylinderRotation.root_near_cutoff
#check SuperZeta.MellinCylinderRotation.cylinder_root_projection
#check SuperZeta.MellinCylinderRotation.shell_phase_error
#check SuperZeta.MellinCylinderRotation.root_window_stability
#check SuperZeta.MellinCylinderRotation.adaptive_root_marks
#check SuperZeta.CylinderWindowStability.error_tends_to_zero

/-! ## Reflected readings and recovery of the ordered input -/
#check SuperZeta.QuarterOriginalUnivalent.continuation_injective
#check SuperZeta.QuarterReflectedReadings.disk_spectral_order
#check SuperZeta.QuarterReflectedReadings.correction_order_at_two_zeros
#check DottieOriented.SpectralInverse.rootProbes_recover_mark
#check DottieOriented.SpectralInverse.return_from_fresh_root_sums

/-! ## Gaussian transfer and chronological word recovery -/
#check SuperZeta.GaussianSpectralTransfer.spectral_product
#check SuperZeta.GaussianSpectralTransfer.field_order_of_other_factors_nonzero
#check SuperZeta.SignWords.eval_injective
#check SuperZeta.SignWords.real_cap_injective
#check SuperZeta.CapDominance.cap_ratio_injective
#check SuperZeta.HiddenLift.cap_derivatives_iff_map
