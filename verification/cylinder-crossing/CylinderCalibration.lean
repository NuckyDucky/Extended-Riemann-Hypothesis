import CylinderBridge
import RecoveryERH

/-!
# Check the counting formulation against the published result

This file intentionally imports the original patch, host and compression
argument via RecoveryERH. Its only purpose is to supply the counting
statement from the existing proof. The reverse direction is checked
separately in CylinderBridge, which does not import RecoveryERH.
-/

namespace FieldTarget.CylinderTest

theorem collisions_from_compression : Collisions :=
  collisions_iff.mpr (RecoveryPrice.transfer Recovery.matrix_obstruction)

theorem balanced_from_compression : BalancedCounts :=
  balanced_iff_collisions.mpr collisions_from_compression

end FieldTarget.CylinderTest

#check FieldTarget.CylinderTest.collisions_from_compression
#print axioms FieldTarget.CylinderTest.collisions_from_compression

#check FieldTarget.CylinderTest.balanced_from_compression
#print axioms FieldTarget.CylinderTest.balanced_from_compression
