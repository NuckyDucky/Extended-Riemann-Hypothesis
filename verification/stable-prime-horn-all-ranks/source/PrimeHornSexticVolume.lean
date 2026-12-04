import PrimeHornVolume
import SexticTraceArea

namespace PrimeHorn

open FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

noncomputable section

theorem sextic_reading_measurable : Measurable exactTraceReading := by
  rw [funext exactTraceReading_eq]
  exact discriminant23_classFactor_primeWindow_poleData.meas

/-- The positive-reading disks are above the axis and the negative-reading
disks are below it. Their volumes are measured along the log cutoff. -/
def sexticSmallerDiskVolume (δ U : ℝ) : ℝ :=
  min (signedDiskVolume 1 exactTraceReading U ((1 + δ) * U))
    (signedDiskVolume (-1) (fun u => -exactTraceReading u) U ((1 + δ) * U))

def CofinalSexticVolumes : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    sexticSmallerDiskVolume δ U ≤ Real.exp (κ * U)


end
end PrimeHorn

#print axioms PrimeHorn.sextic_reading_measurable
#print axioms PrimeHorn.sexticSmallerDiskVolume
#print axioms PrimeHorn.CofinalSexticVolumes
