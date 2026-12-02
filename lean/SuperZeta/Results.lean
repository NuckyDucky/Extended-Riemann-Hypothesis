import SuperZeta.Dottie
import SuperZeta.UnitSpectrum
import SuperZeta.SpecialValues
import SuperZeta.CorrectionKernel
import SuperZeta.CorrectionHighBand
import SuperZeta.MellinKernelSeries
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
