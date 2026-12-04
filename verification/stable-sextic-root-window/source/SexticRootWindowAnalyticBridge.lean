import SexticTraceArea
import PrimeHornSexticVolume
import Discriminant23PrimeAreaClosure

namespace SuperZetaResearch.LiuComparison

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget Finset NumberField
open SuperZetaResearch.Discriminant23SplitMass
open private threeCyclePrimes cyclePrimes_eq_nonsplit from SexticTraceAverage
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
open scoped Classical

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

def exactTraceSmallerArea (δ U : ℝ) : ℝ :=
  min (windowPositiveArea exactTraceReading 0 δ U)
    (windowPositiveArea (fun u => -exactTraceReading u) 0 δ U)

theorem exactTraceSmallerArea_eq (δ U : ℝ) :
    exactTraceSmallerArea δ U = discriminant23SmallerPrimeArea δ U := by
  rw [exactTraceSmallerArea, discriminant23SmallerPrimeArea, funext exactTraceReading_eq]

def CofinalExactTraceArea : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    exactTraceSmallerArea δ U ≤ Real.exp (κ*U)

theorem sexticRH_of_mod23_and_exactTraceArea
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hArea : CofinalExactTraceArea) : DedekindZetaRH L23 := by
  apply discriminant23_dedekindRH_of_cofinal_prime_areas
    (dedekindZetaRH_of_cyclotomic_embedding 23 F23 discriminant23_cyclotomicEmbedding hD)
  simpa only [CofinalExactTraceArea,exactTraceSmallerArea_eq] using hArea

end
end SuperZetaResearch.LiuComparison

namespace PrimeHorn

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

noncomputable section

theorem sextic_smaller_volume_eq_exact_area (δ U : ℝ) :
    sexticSmallerDiskVolume δ U = exactTraceSmallerArea δ U := by
  have hneg : Measurable (fun u : ℝ => -exactTraceReading u) :=
    sextic_reading_measurable.neg
  unfold sexticSmallerDiskVolume exactTraceSmallerArea
  rw [signed_disk_volume_eq sextic_reading_measurable, signed_disk_volume_eq hneg]
  simp [windowPositiveArea]

theorem cofinal_sextic_volume_iff_area : CofinalSexticVolumes ↔ CofinalExactTraceArea := by
  simp only [CofinalSexticVolumes, CofinalExactTraceArea, sextic_smaller_volume_eq_exact_area]

theorem sextic_rh_of_cofinal_volumes
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hVolume : CofinalSexticVolumes) : DedekindZetaRH Discriminant23GaloisField :=
  sexticRH_of_mod23_and_exactTraceArea hD (cofinal_sextic_volume_iff_area.mp hVolume)

end
end PrimeHorn

#check @SuperZetaResearch.LiuComparison.sexticRH_of_mod23_and_exactTraceArea
#check @PrimeHorn.sextic_smaller_volume_eq_exact_area
#check @PrimeHorn.cofinal_sextic_volume_iff_area
#check @PrimeHorn.sextic_rh_of_cofinal_volumes
#print axioms SuperZetaResearch.LiuComparison.sexticRH_of_mod23_and_exactTraceArea
#print axioms PrimeHorn.sextic_smaller_volume_eq_exact_area
#print axioms PrimeHorn.cofinal_sextic_volume_iff_area
#print axioms PrimeHorn.sextic_rh_of_cofinal_volumes
