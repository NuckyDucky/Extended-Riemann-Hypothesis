import FormalTargets.BombieriLangConjecture
import FormalTargets.BombieriLangHypersurface
import Exploratory.ProjectiveVarietyTransfer

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace FormalTargetFourthPass

/-- Compatibility of polynomial evaluation with the integral coefficient map. -/
theorem aevalIntThroughField {σ k F : Type} [Field k] [Field F] [Algebra k F]
    (x : σ → F) (P : MvPolynomial σ ℤ) :
    aeval x (MvPolynomial.map (Int.castRingHom k) P) = aeval x P := by
  have hc : (algebraMap k F).comp (Int.castRingHom k) = algebraMap ℤ F := by
    first
    | exact Subsingleton.elim _ _
    | ext z <;> simp
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc]

/-- A supplied homogeneous nonzero-mod-ideal certificate gives nondensity.
This is supporting evidence, not the full FromEquations relationship. -/
theorem hypersurfaceCertificate_nonDensity
    (k F : Type) [Field k] [Field F] [Algebra k F]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (Ψ : MvPolynomial (Fin (V.M+1)) ℤ) (e : ℕ)
    (hhom : (MvPolynomial.map (Int.castRingHom k) Ψ).IsHomogeneous e)
    (hne : MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal)
    (hz : ∀ x : Fin (V.M+1) → F,
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.IsPoint
        (FormalTargetResearch.projectiveVarietyEquiv k V) x → aeval x Ψ = 0) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.PointsNotDense V F := by
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, hhom, hne, ?_⟩
  intro x hx
  rw [aevalIntThroughField (k := k) x Ψ]
  exact hz x hx

#print axioms aevalIntThroughField
#print axioms hypersurfaceCertificate_nonDensity
end FormalTargetFourthPass
