import SignedPrimePairEndgame
import SignedPrimePairWitness

/-! Full native environment. The supplied statement includes pole removal.
The same field carries the zero, signed two-point excess and cutoff count. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow LiuStepFive

theorem supplied_erh_of_few_peak_cells
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      FewPeakCells (weight (base L) L)) :
    ExtendedRiemannHypothesis.Statement :=
  NinthPass.supplied_erh_iff_all_field_rh.mpr fun K _ _ => all_fields_of_few_peak_cells h K

theorem failure_forces_many_peak_cells (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] F) ∧
      (∃ w : ℂ, 1/2 < w.re ∧ w.re ≤ 7/8 ∧ 0 ≤ w.im ∧ mixedThetaContinuation F w = 0) ∧
      ManyPeakCells (weight (base F) F) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
        Real.exp (ε*U) < farIntegral (weight (base F) F) ⌊Real.exp (ε*U)⌋₊ U ((1+δ)*U) := by
  obtain ⟨F,fl,nf,gal,root,inc,hz,hp⟩ := failure_forces_distant_pairs h
  have hn : ¬ DedekindZetaRH F := by
    intro hf
    obtain ⟨w,hl,hr,_,hw⟩ := hz
    have hh := (dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind F)).mp hf
    exact hl.ne' (hh w (by linarith) (by linarith) hw)
  exact ⟨F,fl,nf,gal,root,inc,hz,bad_field_many_peaks F hn,hp⟩

theorem tau_liu_at_peak (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (H m : ℕ) (h : 0 < peak (weight K L) H m) (E : ℝ)
    (he : (E * Real.log m)^2 ≤ bandCost (weight K L) H m) :
    0 < tauCell (primeMarks K L) m ∧
    2 * bandCost (weight K L) H m <
      (tauCell (primeMarks K L) m)^2 - nearSum (weight K L) H m ∧
    ∃ k < m, E < (Module.finrank ℚ K : ℝ) * splitCellSuffixCount K m k -
        (Module.finrank ℚ L : ℝ) * splitCellSuffixCount L m k := by
  obtain ⟨hs,hf,_⟩ := peak_witness _ _ _ h
  rw [← far_eq_tau_minus_near K L, tauCell_eq]
  exact ⟨hs,hf,peak_forces_suffix K L H m h E he⟩

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.supplied_erh_of_few_peak_cells
#print axioms FieldTarget.PrimePairs.failure_forces_many_peak_cells
#print axioms FieldTarget.PrimePairs.tau_liu_at_peak
