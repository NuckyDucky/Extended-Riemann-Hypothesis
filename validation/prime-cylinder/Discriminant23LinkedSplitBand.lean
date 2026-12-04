import Discriminant23HybridBand
import DirectAbelianScope

namespace FieldTarget

open ArtinPrimitiveRootsConjecture NumberField Set
open SuperZeta.StirlingCorrection

/-- The linked rational Dirichlet proof supplies RH for the quadratic reference.
The cofinal prime-area bound and the inner Dottie cover concern the sextic. -/
theorem discriminant23_dedekindRH_of_linked_base_and_split_band
    {κ δ : ℝ} (hκ : 0 < κ) (hκedge : κ ≤ 3 / 8) (hδ : 0 < δ)
    (hArea : ∀ U₀ : ℝ, ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U))
    (hInner : HasDiscriminant23InnerDottieCover κ) :
    DedekindZetaRH Discriminant23GaloisField :=
  discriminant23_dedekindRH_of_base_and_split_band linked_discriminant23_base
    hκ hκedge hδ hArea hInner

#check @discriminant23_dedekindRH_of_linked_base_and_split_band
#print axioms discriminant23_dedekindRH_of_linked_base_and_split_band

end FieldTarget
