import GreenFixedVerdict

/-! Field-by-field descent. The upper field can be chosen before the
exponent is requested. All area tests use that upper field's own primes. -/
noncomputable section
namespace GreenFieldCover
open FieldTarget ArtinPrimitiveRootsConjecture GreenFixedVerdict
local notation "K₀" => Discriminant23GaloisField

theorem same (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (h : Plan M) : DedekindZetaRH M :=
  dedekindRH_of_centered_split_area M
    ((GreenFieldPulse.criterion M).mp ((criterion M).mp h))

theorem descend {K : Type*} [Field K] [NumberField K]
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (i : K →ₐ[ℚ] M) (h : Plan M) : DedekindZetaRH K :=
  dedekindZetaRH_of_galois_embedding K M i (same M h)

def Covered (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M)
    (_ : K →ₐ[ℚ] M), Plan M

def Everywhere (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    (K →ₐ[ℚ] M) → Persistent M

theorem covered {K : Type*} [Field K] [NumberField K]
    (h : Covered K) : DedekindZetaRH K := by
  obtain ⟨M,_,_,_,i,hp⟩ := h
  exact descend M i hp

theorem obstruction (K : Type*) [Field K] [NumberField K] :
    Everywhere K ↔ ¬ Covered K := by
  constructor
  · rintro h ⟨M,f,n,g,i,hp⟩
    exact (persistent_iff M).mp (h M i) hp
  · intro h M f n g i
    exact (persistent_iff M).mpr fun hp => h ⟨M,f,n,g,i,hp⟩

theorem everywhere {K : Type*} [Field K] [NumberField K]
    (bad : ¬ DedekindZetaRH K) : Everywhere K :=
  (obstruction K).mpr (mt covered bad)

theorem all_fields
    (supply : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (K₀ →ₐ[ℚ] F) → Covered F)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun F _ _ _ hz hi => covered (supply F hz hi)) K

theorem failure {K : Type*} [Field K] [NumberField K] (bad : ¬ DedekindZetaRH K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (K₀ →ₐ[ℚ] F) ∧
      ¬ DedekindZetaRH F ∧ Persistent F ∧ Everywhere F := by
  by_contra h
  apply bad
  apply allRH_of_twelfth_root_sextic_overfield_RH _ K
  intro F f n g hz hi
  by_contra hf
  have he := everywhere hf
  exact h ⟨F,f,n,g,hz,⟨hi⟩,hf,he F (AlgHom.id ℚ F),he⟩

#print axioms same
#print axioms descend
#print axioms covered
#print axioms obstruction
#print axioms everywhere
#print axioms all_fields
#print axioms failure
end GreenFieldCover
