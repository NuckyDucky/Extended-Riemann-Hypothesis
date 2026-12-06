import SuperZeta.MellinCylinderShell
import SexticRootWindowTerminal

namespace PrimeHorn.SexticRotation

/-- Apply the field criterion to the rotations of the actual recovered Mellin roots. -/
theorem sexticRH_of_mellin_root_volumes (h : ℝ)
    (budget : CofinalMarkedVolumes (SuperZeta.MellinCylinderRotation.rootMark h)) :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH FieldTarget.Discriminant23GaloisField :=
  sexticRH_of_marked_volumes h (SuperZeta.MellinCylinderRotation.rootMark h)
    (SuperZeta.MellinCylinderRotation.root_mark_error h) budget

end PrimeHorn.SexticRotation

#print axioms PrimeHorn.SexticRotation.sexticRH_of_mellin_root_volumes
