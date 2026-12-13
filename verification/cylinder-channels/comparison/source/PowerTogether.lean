import PowerSigned
import FourRoutes

namespace FieldTarget.PowerRadical
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Filter Real
open MinimalCompositum PrimeHorn PrimePairs CylinderBand.Twelve

/-- The area receiver uses the radical test as input. -/
theorem tower_of_radical (h : CofinalRadicalArea) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField := by
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact tower_of_restricted_area P ((cofinal_area_iff_radical P).mpr h)

/-- Both implications work independently of the derived comparison result. -/
theorem upper_iff_radical : DedekindZetaRH Upper ↔ CofinalRadicalArea := by
  refine ⟨fun h => ?_, fun h => (tower_of_radical h).1⟩
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  apply (cofinal_area_iff_radical P).mp
  exact (cofinalPositiveCellArea_congr (fun _ hm => ChannelField.restricted_score P hm)).mpr
    ((SharpAssembly.rh_iff_sharp Upper).mp h).area

/-- Here the comparison result supplies the area hypothesis. -/
theorem cofinal_radical : CofinalRadicalArea := by
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact (cofinal_area_iff_radical P).mp (SharpAssembly.cylinder_three_areas P).1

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
  obtain ⟨δ,hd,hg⟩ := FourRoutes.cylinder P ε he he' l r hl hlr hr
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((SharpAssembly.overfield Upper).same_width
    (show 0 < ε/2 by positivity) (by linarith))
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hf,hs,hb⟩ := hg (max t (max R (log 46)))
  obtain ⟨ht,hR',h46⟩ := (show t ≤ U ∧ R ≤ U ∧ log 46 ≤ U by
    simpa only [max_le_iff] using hU)
  refine ⟨U,ht,hu,hf,hs,hb,(signed_area_tendsto P _ _ _).eventually (eventually_lt_nhds ?_)⟩
  rw [ChannelField.restricted_area P h46]
  exact (hR U hR' δ (hl.trans hd.1) (hd.2.trans hr).le).1.trans_lt
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hu))

end FieldTarget.PowerRadical

#print axioms FieldTarget.PowerRadical.tower_of_radical
#print axioms FieldTarget.PowerRadical.upper_iff_radical
#print axioms FieldTarget.PowerRadical.cofinal_radical
#print axioms FieldTarget.PowerRadical.cylinder_together
