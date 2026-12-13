import CylinderAllocationBridge
import DedekindDiscriminant23DottieReading
import Discriminant23PaintedFrobenius

namespace FieldTarget.Results
open PrimeHorn PrimeHorn.PrimePair

/-! Use the already authenticated FieldResults consumer. Avoid importing the old
PrimeCylinderAudit module just to recover a theorem available through this route. -/
theorem rank_area_of_pair_budget (P : PlaceChoices) (h : CofinalPairBudget) :
    AllRanks.CofinalGreenRankArea P := by
  intro κ hk hk'
  obtain ⟨δ,hδ,good⟩ := h κ hk hk'
  refine ⟨δ,hδ,?_⟩
  intro t
  obtain ⟨U,hU,N,hN,A,hA⟩ := good t
  have hu : 0 ≤ U := (le_max_right _ _).trans hU
  have hub : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hδ.le hu]
  exact ⟨U,(le_max_left _ _).trans hU,by linarith [area_add_overlap_le A P hu hub hN]⟩

theorem character_line_of_pair_budget (P : PlaceChoices) (h : CofinalPairBudget) :
    StripZerosOnLine discriminant23CharacterFold := by
  exact (discriminant23_dedekindRH_iff_character linked_discriminant23_base).mp
    (sexticRH_of_pair_budget P h)

end FieldTarget.Results

#print axioms FieldTarget.Results.rank_area_of_pair_budget
#print axioms FieldTarget.Results.character_line_of_pair_budget
#check @FieldTarget.CylinderWindows.shell_from_normal_and_corner
#check @FieldTarget.s3_markedRepresentation_trace
#check @FieldTarget.readPaint_pack
#check @FieldTarget.discriminant23_dedekind_zero_iff_base_or_character
