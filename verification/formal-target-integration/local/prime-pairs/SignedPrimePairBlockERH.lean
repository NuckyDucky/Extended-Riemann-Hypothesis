import SignedPrimePairLinked
import SignedPrimePairVariation

/-! Link the square-block test to the supplied statement. A failed area
criterion forces many peaks. No converse from excess to a zero is assumed. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
noncomputable section

theorem supplied_erh_of_block_area
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      CofinalPositiveCellArea (blockScore (base L) L)) :
    ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro K _ _
  refine all_fields_of_peaks ?_ K
  intro L _ _ _ root inc
  exact (peak_iff_area (base L) L).mpr ((square_block_area_iff (base L) L).mp (h L root inc))

theorem supplied_erh_of_upward_variation
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      VariationBudget (primeMarks (base L) L)) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_block_area
  intro L _ _ _ root inc
  exact variation_to_block_area (base L) L (h L root inc)

theorem persistent_forces_many_peaks (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] (h : PersistentBlockExcess K L) :
    ManyPeakCells (weight K L) := by
  have hn := (persistent_block_excess_iff K L).mp h
  have hf : ¬ FewPeakCells (weight K L) :=
    fun hc => hn ((peak_iff_area K L).mp (peaks_of_few_cells K L hc))
  unfold FewPeakCells at hf
  push Not at hf
  obtain ⟨κ,hk,hk',g⟩ := hf
  refine ⟨κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := g δ hd
  exact ⟨max t 0,fun U hU => ht U ((le_max_left _ _).trans hU) ((le_max_right _ _).trans hU)⟩

theorem bad_field_persistent_blocks (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : ¬ DedekindZetaRH L) : PersistentBlockExcess (base L) L := by
  let F := base L
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  apply (persistent_block_excess_iff F L).mpr
  intro h
  exact hn (dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area L
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin)
    ((relativeDedekindPrimeArea_iff_splitDifference F L).mpr
      ((cofinalRelativeNonsplitArea_iff_splitDifference F L).mp
        ((peak_iff_relative F L).mp ((peak_iff_area F L).mpr h)))))

theorem failure_forces_persistent_blocks (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] F) ∧
      (∃ w : ℂ, 1/2 < w.re ∧ w.re ≤ 7/8 ∧ 0 ≤ w.im ∧ mixedThetaContinuation F w = 0) ∧
      PersistentBlockExcess (base F) F ∧ ManyPeakCells (weight (base F) F) := by
  obtain ⟨F,fl,nf,gal,root,inc,hz,hp,_⟩ := failure_forces_many_peak_cells h
  refine ⟨F,fl,nf,gal,root,inc,hz,bad_field_persistent_blocks F ?_,hp⟩
  intro hf
  obtain ⟨w,hl,hr,_,hw⟩ := hz
  have hh := (dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind F)).mp hf
  exact hl.ne' (hh w (by linarith) (by linarith) hw)

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.supplied_erh_of_block_area
#print axioms FieldTarget.PrimePairs.supplied_erh_of_upward_variation
#print axioms FieldTarget.PrimePairs.persistent_forces_many_peaks
#print axioms FieldTarget.PrimePairs.bad_field_persistent_blocks
#print axioms FieldTarget.PrimePairs.failure_forces_persistent_blocks
