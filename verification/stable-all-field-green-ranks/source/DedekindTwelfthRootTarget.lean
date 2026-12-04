import DedekindCyclicZetaDescent
import DedekindZetaZeroFree.Arithmetic.Kummer.TwelfthCyclotomicExtension

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DedekindZetaZeroFree
open scoped NumberField

theorem dedekindZetaRH_of_galois_twelfthRoot_fields
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → DedekindZetaRH L)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  refine dedekindZetaRH_of_all_galois_over_rat (fun F _ _ _ ↦ ?_) K
  let E := CyclotomicField 12 F
  let L := RationalNormalClosure E
  let ι : E →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ E L
  obtain ⟨hGal, _, _, ζ, hζ, _⟩ := cyclotomic12_context F
  let : IsGalois F E := hGal
  have hL : DedekindZetaRH L := h L ⟨ι ζ, hζ.map_of_injective ι.injective⟩
  exact dedekindZetaRH_of_galois_extension F E
    (dedekindZetaRH_of_rational_normalClosure E hL)

#print axioms dedekindZetaRH_of_galois_twelfthRoot_fields

end FieldTarget
