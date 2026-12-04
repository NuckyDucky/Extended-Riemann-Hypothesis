import HeckeStableChallenge
import HuTransportedProof

/-! Stable native entry point for the actual replayed Hu proof. -/
namespace HeckeSevenEighths

theorem heckeL_zeroFree : heckeL_zeroFreeStatement :=
  HuArchived.HeckeSevenEighths.heckeL_zeroFree

#check @heckeL_zeroFree
#print axioms heckeL_zeroFree

end HeckeSevenEighths
