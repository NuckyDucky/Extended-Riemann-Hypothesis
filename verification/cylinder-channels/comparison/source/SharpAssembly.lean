import DerivedComparisonERH
import FieldPolynomial
import SplitPrefix
import SharpPairs
import TurnReceiver

namespace FieldTarget.PrimePairs.SharpAssembly
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open OAI.NumberTheory.ExtendedRiemannHypothesis
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

/-- This estimate is for rational primes splitting completely. It includes
the degree in the mark and uses the exact integer shell width. -/
theorem centered (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : DedekindZetaRH K) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      |centeredSplitPrimeCellScore K m| ≤ C * (m:ℝ)^(1/2+ε) := by
  obtain ⟨g,hg,_⟩ := existsContinuation K
  exact SplitPrefix.centered_bound h hg (FieldPolynomial.growth hg) ε hε hε'

theorem relative_of_rh (K L : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    (hK : DedekindZetaRH K) (hL : DedekindZetaRH L) :
    SharpScore (weight K L) := by
  intro ε hε hε'
  obtain ⟨A,hA,M,hM⟩ := centered K hK ε hε hε'
  obtain ⟨B,hB,N,hN⟩ := centered L hL ε hε hε'
  refine ⟨B + A + 1, by positivity, max M N, fun m hm => ?_⟩
  rw [degree_score, add_mul, add_mul]
  exact (abs_sub _ _).trans ((add_le_add (hN m ((le_max_right _ _).trans hm))
    (hM m ((le_max_left _ _).trans hm))).trans (le_add_of_nonneg_right (by positivity)))

/-- The logical equivalences use the rational Dirichlet input for the
maximal abelian subfield and do not need either of the tensor bounds. -/
theorem rh_iff_sharp (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L ↔ SharpScore (weight (base L) L) := by
  let : IsAbelianGalois ℚ (base L) := commutator_fixedField_isAbelian ℚ L
  exact ⟨relative_of_rh (base L) L (alpoge_base_rh L),
    fun h => ChannelField.field_of_area L h.area⟩

theorem rh_iff_blocks (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L ↔ CofinalPositiveCellArea (blockScore (base L) L) :=
  ⟨fun h => ((rh_iff_sharp L).mp h).blocks,
    fun h => ChannelField.field_of_area L ((square_block_area_iff (base L) L).mp h)⟩

theorem rh_iff_nonsplit (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L ↔ CofinalPositiveCellArea (GeneralReceiver.nonsplitScore L) := by
  let : IsAbelianGalois ℚ (base L) := commutator_fixedField_isAbelian ℚ L
  exact ⟨fun h => (AbelianCenter.cofinal_iff_relative (base L) L).mp
    ((rh_iff_sharp L).mp h).area, GeneralReceiver.field_of_nonsplit L⟩

theorem rh_iff_pairs (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L ↔ PairBudget (weight (base L) L) :=
  ⟨fun h => ((rh_iff_sharp L).mp h).pairs, field_of_pairs L⟩

/-- The bounds work for two arbitrary Galois fields, without a tower assumption. -/
theorem sharp (K L : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L] :
    SharpScore (weight K L) :=
  relative_of_rh K L (DerivedComparisonERH.field_rh K) (DerivedComparisonERH.field_rh L)

theorem overfield (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    SharpScore (weight (base L) L) :=
  (rh_iff_sharp L).mp (DerivedComparisonERH.field_rh L)

open MinimalCompositum PrimeHorn CylinderBand.Twelve

theorem cylinder_sharp (P : PlaceChoices) : SharpScore (restrictedMark P) := by
  intro ε hε hε'
  obtain ⟨C,hC,M,hM⟩ := overfield Upper ε hε hε'
  refine ⟨C,hC,max M 46, fun m hm => ?_⟩
  rw [ChannelField.restricted_score P ((le_max_right _ _).trans hm)]
  exact hM m ((le_max_left _ _).trans hm)

theorem cylinder_three_areas (P : PlaceChoices) :
    CofinalPositiveCellArea (score (restrictedMark P)) ∧
    CofinalPositiveCellArea (turnExcess P) ∧ CofinalPositiveCellArea (identityDeficit P) := by
  have h := (cylinder_sharp P).area
  exact ⟨h, (cofinal_iff_turnExcess P).mp h, (cofinal_iff_identityDeficit P).mp h⟩

end FieldTarget.PrimePairs.SharpAssembly
#print axioms FieldTarget.PrimePairs.SharpAssembly.centered
#print axioms FieldTarget.PrimePairs.SharpAssembly.relative_of_rh
#print axioms FieldTarget.PrimePairs.SharpAssembly.rh_iff_sharp
#print axioms FieldTarget.PrimePairs.SharpAssembly.rh_iff_blocks
#print axioms FieldTarget.PrimePairs.SharpAssembly.rh_iff_nonsplit
#print axioms FieldTarget.PrimePairs.SharpAssembly.rh_iff_pairs
#print axioms FieldTarget.PrimePairs.SharpAssembly.sharp
#print axioms FieldTarget.PrimePairs.SharpAssembly.overfield
#print axioms FieldTarget.PrimePairs.SharpAssembly.cylinder_sharp
#print axioms FieldTarget.PrimePairs.SharpAssembly.cylinder_three_areas
