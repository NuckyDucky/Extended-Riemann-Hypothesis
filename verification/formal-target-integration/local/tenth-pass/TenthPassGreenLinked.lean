import DottieGlobalTailLinked
import GreenBlockVolume
import SexticJoinedWindows
import CompactDirichletFieldLink
import SexticRootWindowAnalyticBridge

/-! Use the original green-gap refinement with the actual linked sextic
and compact Dirichlet suppliers. Every cofinal estimate remains explicit. -/
namespace FieldTarget.TenthPass
open ArtinPrimitiveRootsConjecture PrimeHorn
open PrimeHorn.GreenBlockVolume
open SuperZetaResearch.LiuComparison

theorem sexticRH_of_long_and_join (P : PlaceChoices)
    (h : CofinalLongAndJoin P) : DedekindZetaRH Discriminant23GaloisField :=
  sextic_rh_of_cofinal_volumes
    ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
    ((cofinal_long_and_join_iff P).mp h)

theorem character_tail_of_long_and_join (P : PlaceChoices)
    (h : CofinalLongAndJoin P) :
    ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 7 / 8 → 31 < w.im →
      discriminant23CharacterFold w ≠ 0 :=
  EighthPass.sexticRH_iff_character_tail.mp (sexticRH_of_long_and_join P h)

theorem sextic_weighted_cover_of_long_and_join (P : PlaceChoices)
    (h : CofinalLongAndJoin P) :
    HasDottieCompletedWeightedSamplesToSevenEighths Discriminant23GaloisField :=
  (EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths
    Discriminant23GaloisField).mp (sexticRH_of_long_and_join P h)

#check @sexticRH_of_long_and_join
#check @character_tail_of_long_and_join
#check @sextic_weighted_cover_of_long_and_join
#print axioms sexticRH_of_long_and_join
#print axioms character_tail_of_long_and_join
#print axioms sextic_weighted_cover_of_long_and_join
end FieldTarget.TenthPass
