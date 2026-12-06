import DottieReinforcementCore
import DedekindDiscriminant23DottieReading
import DedekindFiniteStripCounts

/-!
This module separates the finite-height adapter from its analytic suppliers.
Its premises concern the actual quadratic continuation and actual class-character
fold. An equality of complete multiplicity counts supplies the character premise.
No premise is supplied here at height 31, and no unconditional height-31 or RH
result is claimed. The existing unconditional integration remains unchanged.
-/

namespace FieldTarget

open Complex Metric Set
open SuperZeta.StirlingCorrection

/-- The two lower-level inputs needed by the finite-height field adapter. -/
structure DottieFiniteHeightInput (H : ℝ) : Prop where
  base_nonzero : ∀ (w : ℂ), 1 / 2 < w.re → w.re < 1 → |w.im| ≤ H →
    mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0
  character_on_line : ∀ (w : ℂ), 0 < w.re → w.re < 1 → |w.im| ≤ H →
    discriminant23CharacterFold w = 0 → w.re = 1 / 2

/-- A complete class-factor census supplies the second input. `hf` identifies
the counted function with the project's actual class-character fold. -/
theorem DottieFiniteHeightInput.ofCount {H : ℝ} (f : NonzeroEntireFunction)
    (hf : f.toFun = discriminant23CharacterFold)
    (hBase : ∀ (w : ℂ), 1 / 2 < w.re → w.re < 1 → |w.im| ≤ H →
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0)
    (hCount : f.stripZeroCount H (fun _ => True) =
      f.stripZeroCount H (fun w => w.re = 1 / 2)) : DottieFiniteHeightInput H where
  base_nonzero := hBase
  character_on_line := by
    intro w h0 h1 hH hz
    apply (f.stripCounts_equal_iff H).mp hCount w h0 h1 hH
    change f.toFun w = 0
    rw [hf]
    exact hz

/-- The same supplied facts remain usable at every lower height. -/
theorem DottieFiniteHeightInput.restrict {H H' : ℝ} (h : DottieFiniteHeightInput H)
    (hHeight : H' ≤ H) : DottieFiniteHeightInput H' where
  base_nonzero := fun w h0 h1 hH => h.base_nonzero w h0 h1 (hH.trans hHeight)
  character_on_line := fun w h0 h1 hH hz =>
    h.character_on_line w h0 h1 (hH.trans hHeight) hz

/-- Factorization transfers the two inputs to the actual sextic continuation. -/
theorem DottieFiniteHeightInput.field_nonzero {H : ℝ} (h : DottieFiniteHeightInput H)
    {w : ℂ} (hRight : 1 / 2 < w.re) (hOne : w.re < 1) (hHeight : |w.im| ≤ H) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 := by
  intro hz
  rcases (discriminant23_dedekind_zero_iff_base_or_character w
    (by linarith only [hRight]) hOne).mp hz with hBase | hCharacter
  · exact h.base_nonzero w hRight hOne hHeight hBase
  · exact (ne_of_gt hRight)
      (h.character_on_line w (by linarith only [hRight]) hOne hHeight hCharacter)

/-- The class factor adds no off-line zeros within the supplied finite height. -/
theorem DottieFiniteHeightInput.zero_iff_base_off_line {H : ℝ}
    (h : DottieFiniteHeightInput H) {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) (hHeight : |w.im| ≤ H)
    (hOff : w.re ≠ 1 / 2) :
    mixedThetaContinuation Discriminant23GaloisField w = 0 ↔
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w = 0 := by
  constructor
  · intro hz
    rcases (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mp hz with hb | hc
    · exact hb
    · exact False.elim (hOff (h.character_on_line w h0 h1 hHeight hc))
  · intro hz
    exact (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mpr (.inl hz)

/-- Select finite rational certificate data on a fitting right-hand disk. -/
noncomputable def DottieFiniteHeightInput.fieldCertificate {H : ℝ}
    (h : DottieFiniteHeightInput H) (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ H) :
    DottieRationalWeightedCertificate Discriminant23GaloisField T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero Discriminant23GaloisField T n
      (fun _ hw => by
        have hs := dottieScaledRightDisk_strip hw
        exact h.field_nonzero hs.1 hs.2
          ((reinforcement_dottie_abs_height_le hw).trans hFit)))

noncomputable def DottieFiniteHeightInput.baseCertificate {H : ℝ}
    (h : DottieFiniteHeightInput H) (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ H) :
    DottieRationalWeightedCertificate (discriminant23QuadraticSubfield : Type) T n :=
  DottieRationalWeightedCertificate.ofExists
    (exists_dottieRationalWeightedSamples_of_nonzero
      (discriminant23QuadraticSubfield : Type) T n (fun w hw => by
        have hs := dottieScaledRightDisk_strip hw
        exact h.base_nonzero w hs.1 hs.2
          ((reinforcement_dottie_abs_height_le hw).trans hFit)))

theorem DottieFiniteHeightInput.fieldCertificate_valid {H : ℝ}
    (h : DottieFiniteHeightInput H) (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ H) :
    IsDottieCompletedWeightedSampleCertificate Discriminant23GaloisField T n
      (dottieRationalWeight (dottieScaledRightCenter T n)
        (h.fieldCertificate T n hFit).coefficients) :=
  (h.fieldCertificate T n hFit).valid

theorem DottieFiniteHeightInput.weighted_samples {H : ℝ}
    (h : DottieFiniteHeightInput H) (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ H) :
    HasDottieCompletedWeightedSamples Discriminant23GaloisField T n ∧
      HasDottieCompletedWeightedSamples (discriminant23QuadraticSubfield : Type) T n :=
  ⟨(h.fieldCertificate T n hFit).hasSamples, (h.baseCertificate T n hFit).hasSamples⟩

/-- Route the produced certificate through the existing soundness theorem. -/
theorem DottieFiniteHeightInput.nonzero_via_weighted_samples {H : ℝ}
    (h : DottieFiniteHeightInput H) (T : ℝ) (n : ℕ)
    (hFit : |T - 1 / 512| + dottieScaledRadius n ≤ H) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 :=
  (h.fieldCertificate T n hFit).nonzero hw

end FieldTarget
