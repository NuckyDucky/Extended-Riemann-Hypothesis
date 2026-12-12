import SignedPrimePairBlockERH

/-! Use the verified Dirichlet theorem at the maximal abelian subfield.
All field choices and the remaining zero test are kept in one statement. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
noncomputable section

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem alpoge_base_rh : DedekindZetaRH (base L) := by
  let : IsAbelianGalois ℚ (base L) := commutator_fixedField_isAbelian ℚ L
  exact dedekindZetaRH_of_dirichlet_of_abelian
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) (base L)

theorem alpoge_base_ne_zero {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1) :
    mixedThetaContinuation (base L) w ≠ 0 := by
  intro hz
  have hh := (dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind (base L))).mp
    (alpoge_base_rh L)
  exact hl.ne' (hh w (by linarith) hr hz)

def relativeReading (w : ℂ) : ℂ :=
  mixedThetaContinuation L w / mixedThetaContinuation (base L) w

theorem relative_zero_iff {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1) :
    relativeReading L w = 0 ↔ mixedThetaContinuation L w = 0 := by
  simp only [relativeReading,div_eq_zero_iff,alpoge_base_ne_zero L hl hr,or_false]

def RelativeStripClean : Prop :=
  ∀ w : ℂ, 1/2 < w.re → w.re ≤ 7/8 → 0 ≤ w.im → relativeReading L w ≠ 0

theorem clean_of_field_rh (h : DedekindZetaRH L) : RelativeStripClean L := by
  intro w hl hr _ hz
  have hh := (dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind L)).mp h
  exact hl.ne' (hh w (by linarith) (by linarith)
    ((relative_zero_iff L hl (by linarith)).mp hz))

theorem failure_forces_common_obstruction (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] F) ∧
      ¬ IsAbelianGalois ℚ F ∧ DedekindZetaRH (base F) ∧
      PersistentBlockExcess (base F) F ∧ ManyPeakCells (weight (base F) F) ∧
      ¬ FarBudget (weight (base F) F) ∧ ¬ VariationBudget (primeMarks (base F) F) ∧
      ¬ HasDottieCompletedWeightedSamplesToSevenEighths F ∧
      ∃ w : ℂ, 1/2 < w.re ∧ w.re ≤ 7/8 ∧ 0 ≤ w.im ∧
        mixedThetaContinuation (base F) w ≠ 0 ∧ relativeReading F w = 0 := by
  obtain ⟨F,fl,nf,gal,root,inc,⟨w,hl,hr,hi,hw⟩,hb,hp⟩ := failure_forces_persistent_blocks h
  have hz := (relative_zero_iff F hl (by linarith)).mpr hw
  have hn : ¬ DedekindZetaRH F := fun hf => clean_of_field_rh F hf w hl hr hi hz
  refine ⟨F,fl,nf,gal,root,inc,?_,alpoge_base_rh F,hb,hp,?_,?_,?_,
    w,hl,hr,hi,alpoge_base_ne_zero F hl (by linarith),hz⟩
  · intro hab
    let : IsAbelianGalois ℚ F := hab
    exact hn (dedekindZetaRH_of_dirichlet_of_abelian
      (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) F)
  · exact fun hf => hn (field_of_pairs F (far_to_pairs (base F) F hf))
  · exact fun hv => (persistent_block_excess_iff (base F) F).mp hb
      ((square_block_area_iff (base F) F).mp (variation_to_block_area _ _ hv))
  · exact fun hcov => hn
      ((EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths F).mpr hcov)

/-- A field whose arithmetic tests fail can be settled by the relative strip
test. The reverse direction uses the supplied statement only as a premise. -/
theorem supplied_erh_iff_remaining_fields :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
        (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) →
        ¬ IsAbelianGalois ℚ F → PersistentBlockExcess (base F) F →
        ManyPeakCells (weight (base F) F) → ¬ FarBudget (weight (base F) F) →
        RelativeStripClean F := by
  constructor
  · intro h F _ _ _ _ _ _ _ _ _
    exact clean_of_field_rh F (NinthPass.supplied_erh_iff_all_field_rh.mp h F)
  · intro h
    by_contra hn
    obtain ⟨F,fl,nf,gal,root,⟨inc⟩,hna,_,hb,hp,hf,_,_,w,hl,hr,hi,_,hz⟩ :=
      failure_forces_common_obstruction hn
    exact h F root inc hna hb hp hf w hl hr hi hz

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.alpoge_base_rh
#print axioms FieldTarget.PrimePairs.alpoge_base_ne_zero
#print axioms FieldTarget.PrimePairs.relative_zero_iff
#print axioms FieldTarget.PrimePairs.clean_of_field_rh
#print axioms FieldTarget.PrimePairs.failure_forces_common_obstruction
#print axioms FieldTarget.PrimePairs.supplied_erh_iff_remaining_fields
