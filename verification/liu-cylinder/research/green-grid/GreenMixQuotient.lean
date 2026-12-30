import GreenMixSpectrum

namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]

def Relative (E : Over F) : Prop :=
  ∀ Z W : ℂ → ℂ, IsDedekindZeta F Z → IsDedekindZeta E.M W →
    ∀ w : ℂ, 1/2 < w.re → w ≠ 1 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧
      ∀ᶠ s in 𝓝 w, W s = g s * Z s

theorem entire_abelian (E : Over F)
    (hc : ∀ σ τ : E.M ≃ₐ[E.emb.fieldRange] E.M, σ * τ = τ * σ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ Z W : ℂ → ℂ, IsDedekindZeta F Z → IsDedekindZeta E.M W →
        ∀ s : ℂ, s ≠ 1 → W s = g s * Z s := by
  let A : IntermediateField ℚ E.M := E.emb.fieldRange
  let e : F ≃ₐ[ℚ] A := AlgEquiv.ofBijective E.emb.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective E.emb⟩
  obtain ⟨U,V,g,hU,hV,hg,u,v,eq⟩ :=
    DedekindZetaZeroFree.dedekindAbelianQuotient A E.M hc
  refine ⟨g,hg,?_⟩
  intro Z W hZ hW s hs
  have hz := (isDedekindZeta_iff_of_ringEquiv e.toRingEquiv Z).mp hZ
  rw [continuation_eq_off_one hW (show IsDedekindZeta E.M V from ⟨hV,v⟩) hs,
    eq s hs,continuation_eq_off_one hz (show IsDedekindZeta A U from ⟨hU,u⟩) hs]

theorem relative_abelian (E : Over F)
    (hc : ∀ σ τ : E.M ≃ₐ[E.emb.fieldRange] E.M, σ * τ = τ * σ) : Relative E := by
  obtain ⟨g,hg,h⟩ := entire_abelian E hc
  intro Z W hZ hW w _ hw
  refine ⟨g,hg.analyticAt w,?_⟩
  filter_upwards [isOpen_ne.mem_nhds hw] with s hs using h Z W hZ hW s hs

theorem relative_id (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    Relative ({ M := F, emb := AlgHom.id ℚ F } : Over F) := by
  intro Z W hZ hW w _ hw
  refine ⟨fun _ => 1,analyticAt_const,?_⟩
  filter_upwards [isOpen_ne.mem_nhds hw] with s hs
  rw [one_mul]
  exact continuation_eq_off_one hW hZ hs

#print axioms entire_abelian
#print axioms relative_abelian
#print axioms relative_id
end GreenMix
