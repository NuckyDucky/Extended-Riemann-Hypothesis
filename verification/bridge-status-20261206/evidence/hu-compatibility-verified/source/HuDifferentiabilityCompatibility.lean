import HeckeStableChallenge
import Mathlib.Analysis.CStarAlgebra.Classes
import HuTransportedCandidate

/-!
Prepared compatibility proof for the authenticated Hu candidate.
The targeted workflow first checks the actual iff right sides under every
original hypothesis, then compiles, audits and independently replays this module.
Only complex differentiability is adapted; the unchanged native statement
retains every number-field/character quantifier, pole and coefficient clause,
and the exact Re(s)>7/8 zero-free conclusion.
-/

namespace HuDifferentiabilityCompatibility

theorem hasFDerivAtFilter_iff (f : ℂ → ℂ) (f' : ℂ →L[ℂ] ℂ)
    (L : Filter (ℂ × ℂ)) :
    HuArchived.HasFDerivAtFilter f f' L ↔ HasFDerivAtFilter f f' L :=
  (HuArchived.hasFDerivAtFilter_iff_isLittleO
    (𝕜 := ℂ) (f := f) (f' := f') (L := L)).trans
      (hasFDerivAtFilter_iff_isLittleO
        (𝕜 := ℂ) (f := f) (f' := f') (L := L)).symm

theorem hasFDerivWithinAt_iff (f : ℂ → ℂ) (f' : ℂ →L[ℂ] ℂ)
    (s : Set ℂ) (x : ℂ) :
    HuArchived.HasFDerivWithinAt f f' s x ↔ HasFDerivWithinAt f f' s x :=
  hasFDerivAtFilter_iff f f' (SProd.sprod (nhdsWithin x s) (pure x : Filter ℂ))

theorem differentiableWithinAt_iff (f : ℂ → ℂ) (s : Set ℂ) (x : ℂ) :
    HuArchived.DifferentiableWithinAt ℂ f s x ↔ DifferentiableWithinAt ℂ f s x :=
  ⟨fun ⟨f', hf'⟩ => ⟨f', (hasFDerivWithinAt_iff f f' s x).mp hf'⟩,
   fun ⟨f', hf'⟩ => ⟨f', (hasFDerivWithinAt_iff f f' s x).mpr hf'⟩⟩

theorem differentiableOn_iff (f : ℂ → ℂ) (s : Set ℂ) :
    HuArchived.DifferentiableOn ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨fun hf x hx => (differentiableWithinAt_iff f s x).mp (hf x hx),
   fun hf x hx => (differentiableWithinAt_iff f s x).mpr (hf x hx)⟩

theorem nativeHecke : HeckeSevenEighths.heckeL_zeroFreeStatement :=
  fun K _ _ χ =>
    Exists.elim (HuArchived.HeckeSevenEighths.heckeL_zeroFree K χ)
      fun f hf => Exists.elim hf fun P hP =>
        ⟨f, P, hP.1, (differentiableOn_iff f Pᶜ).mp hP.2.1, hP.2.2⟩

end HuDifferentiabilityCompatibility
