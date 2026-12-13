import CylinderERH
import FourRoutes
import PowerSigned

/-!
# Returning from the fixed determinant estimate to signed cancellation

The two fields enter separately through their strip-zero conclusions.
No invocation of global ERH is needed for this application.
-/
namespace FieldTarget.PrimePairs.CylinderERH

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Filter Real
open MinimalCompositum PrimeHorn CylinderBand.Twelve PowerRadical
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

theorem from_tower : SharpScore (weight CommutatorField Upper) := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact SharpAssembly.relative_of_rh CommutatorField Upper PaintedTower.lower upper

theorem cylinder_sharp (P : PlaceChoices) : SharpScore (restrictedMark P) := by
  intro ε hε hε'
  obtain ⟨C,hC,M,hM⟩ := from_tower ε hε hε'
  refine ⟨C,hC,max M 46, fun m hm => ?_⟩
  rw [ChannelField.restricted_score P ((le_max_right _ _).trans hm)]
  exact hM m ((le_max_left _ _).trans hm)

theorem cylinder (P : PlaceChoices) :
    FourRoutes.Together (restrictedMark P) (blockScore CommutatorField Upper) := by
  intro ε he he' l r hl hlr hr
  obtain ⟨δ,hd,hg⟩ := FourRoutes.together_of_sharp from_tower ε he he' l r hl hlr hr
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hf,hs,hb⟩ := hg (max t (log 46))
  have h46 := (le_max_right _ _).trans hU
  refine ⟨U,(le_max_left _ _).trans hU,hu,?_,?_,hb⟩
  · rw [← restricted_far P _ h46]
    exact hf
  · rw [ChannelField.restricted_area P h46]
    exact hs

/-- Keep the original far cutoff at ε. The smaller exponent ε/2 is used
only to obtain strict slack in the signed area at the same start and width. -/
theorem cylinder_together (P : PlaceChoices) :
    ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ l r : ℝ, 0 < l → l < r → r < 1 →
    ∃ δ ∈ Set.Ioo l r, ∀ t : ℝ, ∃ U ≥ t, 0 < U ∧
      farIntegral (restrictedMark P) ⌊exp (ε*U)⌋₊ U ((1+δ)*U) < (3/4)*exp (ε*U) ∧
      positiveAreaCellSum (score (restrictedMark P)) (1/2) U ((1+δ)*U) ≤ exp (ε*U) ∧
      positiveAreaCellSum (blockScore CommutatorField Upper) (1/2) U ((1+δ)*U) ≤ exp (ε*U) ∧
      ∀ᶠ k : ℕ in atTop,
        positiveAreaCellSum (signedRadical k) (1/2) U ((1+δ)*U) < exp (ε*U) := by
  intro ε he he' l r hl hlr hr
  obtain ⟨δ,hd,hg⟩ := cylinder P ε he he' l r hl hlr hr
  obtain ⟨R,hR⟩ := eventually_atTop.mp (from_tower.same_width
    (show 0 < ε/2 by positivity) (by linarith))
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hf,hs,hb⟩ := hg (max t (max R (log 46)))
  obtain ⟨ht,hR',h46⟩ := (show t ≤ U ∧ R ≤ U ∧ log 46 ≤ U by
    simpa only [max_le_iff] using hU)
  refine ⟨U,ht,hu,hf,hs,hb,(signed_area_tendsto P _ _ _).eventually (eventually_lt_nhds ?_)⟩
  rw [ChannelField.restricted_area P h46]
  exact (hR U hR' δ (hl.trans hd.1) (hd.2.trans hr).le).1.trans_lt
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hu))

end FieldTarget.PrimePairs.CylinderERH

#print axioms FieldTarget.PrimePairs.CylinderERH.from_tower
#print axioms FieldTarget.PrimePairs.CylinderERH.cylinder_sharp
#print axioms FieldTarget.PrimePairs.CylinderERH.cylinder
#print axioms FieldTarget.PrimePairs.CylinderERH.cylinder_together
