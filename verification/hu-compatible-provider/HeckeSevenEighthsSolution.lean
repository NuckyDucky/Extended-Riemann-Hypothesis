import HeckeStableChallenge
import HuDifferentiabilityCompatibility

/-! Stable native entry point for the actual replayed Hu proof. -/
namespace HeckeSevenEighths

theorem heckeL_zeroFree : heckeL_zeroFreeStatement :=
  HuDifferentiabilityCompatibility.nativeHecke

#check @heckeL_zeroFree
#print axioms heckeL_zeroFree

end HeckeSevenEighths
