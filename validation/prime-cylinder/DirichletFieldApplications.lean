import CompactDirichletLinked
import PrimeCylinderAudit
import NonCMFieldDescent

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex DyadicPrimeWindow Filter Set

/-- The two continuations agree with the same Dirichlet series on `1 < re s`.
    Uniqueness of analytic continuation identifies them everywhere off `1`. -/
theorem compactLFunction_eq_field_off_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ≠ 1) : Dirichlet435.DirichletCharacter.LFunction χ s = χ.LFunction s := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have hne : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := Dirichlet435.DirichletCharacter.LFunction χ) (g := χ.LFunction) ?_ ?_ hpc hne ?_ hs
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    exact (Dirichlet435.DirichletCharacter.differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  · refine eventually_of_mem ?_ (fun z (hz : 1 < z.re) ↦ ?_)
    · exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)
    · exact (Dirichlet435.DirichletCharacter.LFunction_eq_LSeries χ hz).trans
        (DirichletCharacter.LFunction_eq_LSeries χ hz).symm

theorem publishedDirichletOnFieldPin : DirichletLZerosOnLine := by
  intro N _ χ s lo hi hzero
  have hs : s ≠ 1 := by rintro rfl; simp at hi
  exact Dirichlet435.LFunction_eq_zero_re N χ s lo hi ((compactLFunction_eq_field_off_one χ hs).trans hzero)

theorem sexticRH_of_all_green_areas (P : PrimeHorn.PlaceChoices)
    (area : PrimeHorn.AllRanks.CofinalGreenRankArea P) : DedekindZetaRH Discriminant23GaloisField :=
  PrimeHorn.CylinderAudit.sexticRH_of_rational_dirichlet_and_rank_area P
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) area

/-- The comparison with the maximal abelian subfield now takes only its area estimate. -/
theorem allRH_of_twelfth_root_sextic_relative_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
        CofinalPositiveCellArea (relativeNonsplitPrimeCellScore
          (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_dirichlet_and_twelfth_root_sextic_relative_area
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) area K

#print axioms compactLFunction_eq_field_off_one
#print axioms publishedDirichletOnFieldPin
#print axioms sexticRH_of_all_green_areas
#print axioms allRH_of_twelfth_root_sextic_relative_area

end FieldTarget
