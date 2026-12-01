import PrimeHornVolume
import SexticTraceArea

/-! The two geometric volumes on log cutoff coordinates are the two
areas in the existing discriminant -23 sextic criterion. -/

namespace PrimeHorn

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

noncomputable section

theorem sextic_reading_measurable : Measurable exactTraceReading := by
  rw [funext exactTraceReading_eq]
  exact discriminant23_classFactor_primeWindow_poleData.meas

theorem sextic_disk_measures_lt_top {a b : ℝ} (ha : 0 ≤ a) :
    signedDiskMeasure 1 exactTraceReading a b < ⊤ ∧
    signedDiskMeasure (-1) (fun u => -exactTraceReading u) a b < ⊤ := by
  obtain ⟨C, hC⟩ := discriminant23_classFactor_primeWindow_poleData.growth
  have hM : Continuous (fun u : ℝ => C * Real.exp (2 * u)) := by fun_prop
  have bound {g : ℝ → ℝ} (hg : Measurable g) (habs : ∀ u, |g u| = |exactTraceReading u|) :
      IntegrableOn (fun u => max (g u) 0) (Icc a b) := by
    refine Integrable.mono' hM.integrableOn_Icc (hg.max measurable_const).aestronglyMeasurable ?_
    apply (ae_restrict_iff' measurableSet_Icc).2
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    calc
      max (g u) 0 ≤ |g u| := max_le (le_abs_self _) (abs_nonneg _)
      _ = |logWindow discriminant23PrimeLogWeight (1 / 2) u| := by
        rw [habs, exactTraceReading_eq]
      _ ≤ C * Real.exp (2 * u) := hC u (ha.trans hu.1)
  have hpos := sextic_reading_measurable
  have hneg : Measurable (fun u => -exactTraceReading u) := hpos.neg
  exact ⟨signed_disk_measure_lt_top hpos 1 (bound hpos fun _ => rfl),
    signed_disk_measure_lt_top hneg (-1) (bound hneg fun _ => abs_neg _)⟩

/-- The positive-reading disks are above the axis and the negative-reading
disks are below it. Their volumes are measured along the log cutoff. -/
def sexticSmallerDiskVolume (δ U : ℝ) : ℝ :=
  min (signedDiskVolume 1 exactTraceReading U ((1 + δ) * U))
    (signedDiskVolume (-1) (fun u => -exactTraceReading u) U ((1 + δ) * U))

theorem sextic_smaller_volume_eq_exact_area (δ U : ℝ) :
    sexticSmallerDiskVolume δ U = exactTraceSmallerArea δ U := by
  have hneg : Measurable (fun u : ℝ => -exactTraceReading u) :=
    sextic_reading_measurable.neg
  unfold sexticSmallerDiskVolume exactTraceSmallerArea
  rw [signed_disk_volume_eq sextic_reading_measurable, signed_disk_volume_eq hneg]
  simp [windowPositiveArea]

theorem sextic_smaller_volume_eq_prime_area (δ U : ℝ) :
    sexticSmallerDiskVolume δ U = discriminant23SmallerPrimeArea δ U := by
  rw [sextic_smaller_volume_eq_exact_area, exactTraceSmallerArea_eq]

def CofinalSexticVolumes : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    sexticSmallerDiskVolume δ U ≤ Real.exp (κ * U)

theorem cofinal_sextic_volume_iff_area : CofinalSexticVolumes ↔ CofinalExactTraceArea := by
  simp only [CofinalSexticVolumes, CofinalExactTraceArea, sextic_smaller_volume_eq_exact_area]

theorem sextic_rh_of_cofinal_volumes
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hVolume : CofinalSexticVolumes) : DedekindZetaRH Discriminant23GaloisField :=
  sexticRH_of_mod23_and_exactTraceArea hD (cofinal_sextic_volume_iff_area.mp hVolume)

theorem painted_sextic_ne_zero_of_cofinal_volumes
    {D : Set ℂ} {Address : Type*}
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hVolume : CofinalSexticVolumes) (chart : D ≃ Address) (w : D)
    (hlo : 1 / 2 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient (discriminant23QuadraticSubfield : Type)
      Discriminant23GaloisField chart (chart w) ≠ 0 :=
  paintedSextic_ne_zero_of_exactTraceArea hD (cofinal_sextic_volume_iff_area.mp hVolume)
    chart w hlo hhi

end

end PrimeHorn

#print axioms PrimeHorn.sextic_disk_measures_lt_top
#print axioms PrimeHorn.sextic_smaller_volume_eq_exact_area
#print axioms PrimeHorn.sextic_smaller_volume_eq_prime_area
#print axioms PrimeHorn.cofinal_sextic_volume_iff_area
#print axioms PrimeHorn.sextic_rh_of_cofinal_volumes
#print axioms PrimeHorn.painted_sextic_ne_zero_of_cofinal_volumes
