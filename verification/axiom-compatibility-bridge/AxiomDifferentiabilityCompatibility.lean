import AxiomDedekindStableChallenge
import Mathlib.Analysis.CStarAlgebra.Classes
import AxiomDedekindTransportedCandidate

/-!
An exact compatibility wrapper for the authenticated AxiomMath candidate.
The two actual normed-space iff theorems have a common IsLittleO right side.
Only complex differentiability is adapted; every number-field quantifier,
coefficient identity, and 31/32 nonvanishing conclusion is retained verbatim
through the unchanged native statement constant.
-/

namespace AxiomDifferentiabilityCompatibility

theorem hasFDerivAtFilter_iff (f : ℂ → ℂ) (f' : ℂ →L[ℂ] ℂ)
    (L : Filter (ℂ × ℂ)) :
    AxiomMainArchived.HasFDerivAtFilter f f' L ↔ HasFDerivAtFilter f f' L :=
  (AxiomMainArchived.hasFDerivAtFilter_iff_isLittleO
    (𝕜 := ℂ) (f := f) (f' := f') (L := L)).trans
      (hasFDerivAtFilter_iff_isLittleO
        (𝕜 := ℂ) (f := f) (f' := f') (L := L)).symm

theorem hasFDerivWithinAt_iff (f : ℂ → ℂ) (f' : ℂ →L[ℂ] ℂ)
    (s : Set ℂ) (x : ℂ) :
    AxiomMainArchived.HasFDerivWithinAt f f' s x ↔ HasFDerivWithinAt f f' s x :=
  hasFDerivAtFilter_iff f f' (SProd.sprod (nhdsWithin x s) (pure x : Filter ℂ))

theorem differentiableWithinAt_iff (f : ℂ → ℂ) (s : Set ℂ) (x : ℂ) :
    AxiomMainArchived.DifferentiableWithinAt ℂ f s x ↔ DifferentiableWithinAt ℂ f s x :=
  ⟨fun ⟨f', hf'⟩ => ⟨f', (hasFDerivWithinAt_iff f f' s x).mp hf'⟩,
   fun ⟨f', hf'⟩ => ⟨f', (hasFDerivWithinAt_iff f f' s x).mpr hf'⟩⟩

theorem differentiableOn_iff (f : ℂ → ℂ) (s : Set ℂ) :
    AxiomMainArchived.DifferentiableOn ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨fun hf x hx => (differentiableWithinAt_iff f s x).mp (hf x hx),
   fun hf x hx => (differentiableWithinAt_iff f s x).mpr (hf x hx)⟩

theorem nativeMain : AxiomDedekindStableChallenge.statement :=
  fun K _ _ =>
    Exists.elim (AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero K)
      fun f hf => ⟨f, (differentiableOn_iff f ({1}ᶜ : Set ℂ)).mp hf.1, hf.2⟩

theorem nativeQuantitative : AxiomDedekindStableChallenge.statement :=
  fun K _ _ =>
    Exists.elim (AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero K)
      fun f hf => ⟨f, (differentiableOn_iff f ({1}ᶜ : Set ℂ)).mp hf.1, hf.2⟩

end AxiomDifferentiabilityCompatibility
