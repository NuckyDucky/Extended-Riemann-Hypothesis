import AbelianCenter
import ChannelField
import SignedPrimePairERH

namespace FieldTarget.PrimePairs.GeneralReceiver

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow CellResidual
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

/-- Relative nonsplit mass centered at the degree ratio times the exact shell width. -/
def nonsplitScore (L : Type) [Field L] [NumberField L] (m : ℕ) : ℝ :=
  (Module.finrank ℚ L : ℝ) * relativeNonsplitPrimeCellMass (base L) L m -
    ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ (base L) : ℝ) - 1) * ((m-m/2:ℕ):ℝ)

theorem field_of_nonsplit (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : CofinalPositiveCellArea (nonsplitScore L)) : DedekindZetaRH L := by
  let : IsAbelianGalois ℚ (base L) := commutator_fixedField_isAbelian ℚ L
  exact ChannelField.field_of_area L ((AbelianCenter.cofinal_iff_relative (base L) L).mpr h)

theorem field_of_identity_deficit (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : CofinalPositiveCellArea (centeredSplitPrimeCellScore L)) : DedekindZetaRH L := by
  let : IsAbelianGalois ℚ (base L) := commutator_fixedField_isAbelian ℚ L
  exact ChannelField.field_of_area L ((AbelianCenter.cofinal_iff_centered (base L) L).mpr h)

/-- The one-sided hypothesis is required only on the specified Galois overfields. -/
theorem supplied_erh_of_nonsplit
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      CofinalPositiveCellArea (nonsplitScore L)) :
    ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro K _ _
  apply allRH_of_twelfth_root_sextic_overfield_RH _ K
  intro L _ _ _ root inc
  exact field_of_nonsplit L (h L root inc)

/-- One field witnesses the zero and both persistent excesses on the same windows. -/
theorem failure_forces_nonsplit_and_identity (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      (∃ ζ : L, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] L) ∧
      (∃ w : ℂ, 1/2 < w.re ∧ w.re ≤ 7/8 ∧ 0 ≤ w.im ∧ mixedThetaContinuation L w = 0) ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
        0 ≤ U ∧
        Real.exp (κ*U) < positiveAreaCellSum (nonsplitScore L) (1/2) U ((1+δ)*U) ∧
        Real.exp (κ*U) < positiveAreaCellSum (centeredSplitPrimeCellScore L) (1/2) U ((1+δ)*U) := by
  have bad : ¬ ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → DedekindZetaRH L :=
    fun HH => h (NinthPass.supplied_erh_iff_all_field_rh.mpr
      fun K _ _ => allRH_of_twelfth_root_sextic_overfield_RH HH K)
  push Not at bad
  obtain ⟨L,fl,nf,gal,root,inc,hbad⟩ := bad
  have hz := mt (EighthPass.dedekindZetaRH_iff_seven_eighths_nonnegative_band L).mpr hbad
  push Not at hz
  obtain ⟨a,ha,ha',A⟩ := (not_cofinal_iff_persistent_excess _).mp (mt (field_of_nonsplit L) hbad)
  obtain ⟨b,hb,_,B⟩ := (not_cofinal_iff_persistent_excess _).mp (mt (field_of_identity_deficit L) hbad)
  refine ⟨L,fl,nf,gal,root,⟨inc⟩,hz,min a b,lt_min ha hb,(min_le_left _ _).trans_lt ha',fun δ hδ => ?_⟩
  obtain ⟨x,hx⟩ := A δ hδ
  obtain ⟨y,hy⟩ := B δ hδ
  refine ⟨max x y, fun U hU => ?_⟩
  obtain ⟨hu,hs⟩ := hx U ((le_max_left _ _).trans hU)
  have cmp {k : ℝ} (hk : min a b ≤ k) : Real.exp (min a b * U) ≤ Real.exp (k*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hu)
  exact ⟨hu, (cmp (min_le_left _ _)).trans_lt hs,
    (cmp (min_le_right _ _)).trans_lt (hy U ((le_max_right _ _).trans hU)).2⟩

end
end FieldTarget.PrimePairs.GeneralReceiver

#print axioms FieldTarget.PrimePairs.GeneralReceiver.field_of_nonsplit
#print axioms FieldTarget.PrimePairs.GeneralReceiver.field_of_identity_deficit
#print axioms FieldTarget.PrimePairs.GeneralReceiver.supplied_erh_of_nonsplit
#print axioms FieldTarget.PrimePairs.GeneralReceiver.failure_forces_nonsplit_and_identity
