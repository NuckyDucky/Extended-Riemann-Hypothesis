import CylinderAllocationBridge
import PrimeCylinderAudit
import SexticTriplePaint
import DedekindDiscriminant23DottieReading
namespace FieldTarget.Results
open PrimeHorn PrimeHorn.PrimePair
theorem dottie_boundaries_of_pair_budget (P : PlaceChoices) (h : CofinalPairBudget) :
    ∀ n T, HasSexticDottieBoundary n T := by
  apply CylinderAudit.all_dottie_boundaries_of_cofinal_rank_area P
  intro κ hk hk'
  obtain ⟨δ,hδ,good⟩ := h κ hk hk'
  refine ⟨δ,hδ,?_⟩
  intro t
  obtain ⟨U,hU,N,hN,A,hA⟩ := good t
  have hu : 0 ≤ U := (le_max_right _ _).trans hU
  have hub : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hδ.le hu]
  exact ⟨U,(le_max_left _ _).trans hU,by linarith [area_add_overlap_le A P hu hub hN]⟩
end FieldTarget.Results
#print axioms FieldTarget.Results.dottie_boundaries_of_pair_budget
#check @PrimeHorn.Triples.ordered_prime_paints
#check @FieldTarget.CylinderWindows.shell_from_normal_and_corner
#check @FieldTarget.discriminant23_dedekindRH_iff_character
