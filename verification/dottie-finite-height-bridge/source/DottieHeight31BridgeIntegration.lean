import DottieFiniteHeightBridge
import DottieHeight31Reinforcement

/-!
Prepared connection to the actual height-31 suppliers. This module is deliberately
not a target of the independent conditional-bridge job: its count import still
requires the original Hu provider. It must receive a separate hosted compilation,
axiom audit and root replay after that provider passes. No acceptance of this file
follows from acceptance of DottieFiniteHeightBridge.
-/

namespace FieldTarget

open Complex
open SuperZeta.StirlingCorrection

theorem discriminant23Height31InputViaCompleteCounts : DottieFiniteHeightInput 31 :=
  DottieFiniteHeightInput.ofCount discriminant23CharacterCountingFunction rfl
    (fun _ hRight hOne _ => discriminant23_quadratic_nonzero_right hRight hOne)
    (discriminant23_character_counts_at_thirty_one.1.trans
      discriminant23_character_counts_at_thirty_one.2.symm)

theorem discriminant23_height31_nonzero_via_count_bridge {w : ℂ}
    (hRight : 1 / 2 < w.re) (hOne : w.re < 1) (hHeight : |w.im| ≤ 31) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 :=
  discriminant23Height31InputViaCompleteCounts.field_nonzero hRight hOne hHeight

theorem discriminant23_height31_weighted_samples_via_count_bridge (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ 31) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField T n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type) T n :=
  discriminant23Height31InputViaCompleteCounts.weighted_samples T n hFit

end FieldTarget
