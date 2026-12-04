import PrimeHornAllRanks
import SexticRootWindowAnalyticBridge

namespace PrimeHorn.CylinderAudit
open ArtinPrimitiveRootsConjecture FieldTarget

theorem sexticRH_of_rational_dirichlet_and_rank_area (P : PlaceChoices)
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (h : AllRanks.CofinalGreenRankArea P) : DedekindZetaRH Discriminant23GaloisField :=
  sextic_rh_of_cofinal_volumes (hD 23) ((AllRanks.cofinal_green_rank_area_iff P).mp h)

end PrimeHorn.CylinderAudit

#print axioms PrimeHorn.CylinderAudit.sexticRH_of_rational_dirichlet_and_rank_area
