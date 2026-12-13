import DedekindMixedThetaTail
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta

namespace FieldTarget.PrimePairs.ThetaStrip
open ArtinPrimitiveRootsConjecture Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

/-- Recover the same completed mixed theta integral on either side of the strip.
This is the global off-pole form of the project's mixed theta continuation. -/
theorem uncomplete (hg : IsContinuation K g) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    meromorphicZeta g z = zetaGammaReciprocal K z * (Theta.mixedThetaPair K).Λ z := by
  let P : WeakFEPair ℂ := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  obtain ⟨u, hu, hqu⟩ :=
    entire_division_at_zero (zetaGammaReciprocal K)
      (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  let Z : ℂ → ℂ := fun w => zetaGammaReciprocal K w * P.Λ₀ w - u w * P.f₀
    - zetaGammaReciprocal K w * (P.ε / (1 - w)) * P.g₀
  have hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → Z w = zetaGammaReciprocal K w * P.Λ w :=
    weakFE_uncompletion P hk (zetaGammaReciprocal K) u
      (zetaGammaReciprocal_differentiable K) hu hqu
  have hD : IsDedekindZeta K Z := by
    refine ⟨hZ.1, ?_⟩
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
    have hm : P.Λ w = zetaGammaFactor K w * NumberField.dedekindZeta K w :=
      (P.hasMellin (s := w) (by rwa [hk])).2.symm.trans
        (Theta.hasMellin_mixedThetaPair K hw).2
    rw [hZ.2 w hw0 hw1, hm, ← mul_assoc, zetaGammaReciprocal_mul_factor K w hw, one_mul]
  have hG : IsDedekindZeta K (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  exact (continuation_eq_off_one hG hD h1).trans (hZ.2 z h0 h1)

end FieldTarget.PrimePairs.ThetaStrip
#print axioms FieldTarget.PrimePairs.ThetaStrip.uncomplete
