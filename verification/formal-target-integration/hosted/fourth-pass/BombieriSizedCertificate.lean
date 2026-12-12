import FormalTargets.BombieriLangHypersurface

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Module MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm
open BombieriLangHypersurface.Arithmetic.DivisorialModels
namespace FourthPassHosted

/-- A general-type variety with supplied sized divisorial data receives the
original WithForms certificate at every sufficiently large complexity input.
The original degree/discriminant quantifiers and polynomial bound are retained. -/
theorem sizedGeneralTypeCertificate (G : ℕ → ℕ)
    (hforms : OneHypersurface G) (hsized : SizedDataExist)
    (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ)
    (hgen : IsGeneralType k V.functionField n) (hn : 0 < n) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ d D : ℕ,
      ∃ (Ψ : MvPolynomial (Fin (V.M+1)) ℤ) (e : ℕ),
        Ψ.IsHomogeneous e ∧
        Bounded (2 ^ (G g + 3) ^ (g + 2) +
          2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M+1) → F, V.IsPoint x → aeval x Ψ = 0 := by
  obtain ⟨θ,b,hb,m,T,f,g₀,hdata⟩ := hsized k V n hgen
  refine ⟨g₀, ?_⟩
  intro g hg d D
  obtain ⟨hθ,hsize,hai,halg,hquot,hbig⟩ := hdata g hg
  exact hforms g k θ V b hb n m T f hθ hsize hai halg hquot hbig hn d D

#print axioms sizedGeneralTypeCertificate
end FourthPassHosted
