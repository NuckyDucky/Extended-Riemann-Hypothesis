import PrimeHorn
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-! Geometric volume for a signed real reading along the rail. Each
cross-section is a Euclidean disk. Its area is the positive part of the
specified reading. Negating the reading gives the other solid. -/

namespace PrimeHorn

open Set MeasureTheory

noncomputable section

abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)

def signDiskRadius (value : ℝ) : ℝ :=
  Real.sqrt (max value 0 / Real.pi)

private theorem measurable_signDiskRadius {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun u => signDiskRadius (g u)) :=
  Real.continuous_sqrt.measurable.comp ((hg.max measurable_const).div_const _)

theorem sign_disk_area (value : ℝ) (center : DiskPlane) :
    volume (Metric.ball center (signDiskRadius value)) = ENNReal.ofReal (max value 0) := by
  have hn : 0 ≤ max value 0 / Real.pi := div_nonneg (le_max_right _ _) Real.pi_pos.le
  unfold signDiskRadius
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    ← ENNReal.ofReal_mul (sq_nonneg _), Real.sq_sqrt hn,
    div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The two cross-sections recover the signed reading at a single cutoff. -/
theorem signed_disk_areas_recover (value : ℝ) (above below : DiskPlane) :
    (volume : Measure DiskPlane).real (Metric.ball above (signDiskRadius value)) -
      (volume : Measure DiskPlane).real (Metric.ball below (signDiskRadius (-value))) = value := by
  simp only [measureReal_def, sign_disk_area, ENNReal.toReal_ofReal (le_max_right _ _)]
  by_cases hv : 0 ≤ value
  · rw [max_eq_left hv, max_eq_right (neg_nonpos.mpr hv), sub_zero]
  · have hn := le_of_not_ge hv
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]

/-- In the corner animation, a constant nonzero angular weight cancels against
the mass used to normalize the move. -/
theorem constant_weight_angular_rate (a b angle weight : ℝ) (hw : weight ≠ 0) :
    angle * weight / (weight * (b - a)) = angle / (b - a) := by
  rw [mul_comm weight (b - a), mul_div_mul_right _ _ hw]

/-- The actual stack of open disks in Euclidean transverse coordinates. -/
def diskStack (g : ℝ → ℝ) (center : ℝ → DiskPlane) (a b : ℝ) :
    Set (ℝ × DiskPlane) :=
  {q | q.1 ∈ Icc a b ∧ q.2 ∈ Metric.ball (center q.1) (signDiskRadius (g q.1))}

/-- Lebesgue measure in the axial and transverse coordinates. -/
def diskStackMeasure (g : ℝ → ℝ) (center : ℝ → DiskPlane) (a b : ℝ) : ENNReal :=
  ((volume : Measure ℝ).prod (volume : Measure DiskPlane)) (diskStack g center a b)

theorem disk_stack_measure_eq {g : ℝ → ℝ} {center : ℝ → DiskPlane}
    (hg : Measurable g) (hc : Measurable center) (a b : ℝ) :
    diskStackMeasure g center a b = ∫⁻ u in Icc a b, ENNReal.ofReal (max (g u) 0) := by
  have hset : MeasurableSet (diskStack g center a b) := by
    change MeasurableSet (Prod.fst ⁻¹' Icc a b ∩
      {q : ℝ × DiskPlane | dist q.2 (center q.1) < signDiskRadius (g q.1)})
    refine (measurableSet_Icc.preimage measurable_fst).inter ?_
    exact measurableSet_lt (measurable_snd.dist (hc.comp measurable_fst))
      ((measurable_signDiskRadius hg).comp measurable_fst)
  have hslice (u : ℝ) :
      volume (Prod.mk u ⁻¹' diskStack g center a b) =
        (Icc a b).indicator (fun t => ENNReal.ofReal (max (g t) 0)) u := by
    by_cases hu : u ∈ Icc a b
    · have he : Prod.mk u ⁻¹' diskStack g center a b =
          Metric.ball (center u) (signDiskRadius (g u)) := by
        ext y
        change (u ∈ Icc a b ∧ y ∈ Metric.ball (center u) (signDiskRadius (g u))) ↔ _
        simp only [hu, true_and]
      rw [he, indicator_of_mem hu, sign_disk_area]
    · have he : Prod.mk u ⁻¹' diskStack g center a b = ∅ := by
        ext y
        change (u ∈ Icc a b ∧ y ∈ Metric.ball (center u) (signDiskRadius (g u))) ↔ _
        simp only [hu, false_and, mem_empty_iff_false]
      rw [he, measure_empty, indicator_of_notMem hu]
  rw [diskStackMeasure, Measure.prod_apply hset]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]

def diskStackVolume (g : ℝ → ℝ) (center : ℝ → DiskPlane) (a b : ℝ) : ℝ :=
  (diskStackMeasure g center a b).toReal

theorem disk_stack_volume_eq {g : ℝ → ℝ} {center : ℝ → DiskPlane}
    (hg : Measurable g) (hc : Measurable center) (a b : ℝ) :
    diskStackVolume g center a b = ∫ u in Icc a b, max (g u) 0 := by
  rw [diskStackVolume, disk_stack_measure_eq hg hc]
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => le_max_right (g u) 0)
    ((hg.max measurable_const).aestronglyMeasurable)

/-- Choosing side 1 or -1 puts the disk tangent to the rail from above or below. -/
def signDiskCenter (side : ℝ) (g : ℝ → ℝ) (u : ℝ) : DiskPlane :=
  (side * signDiskRadius (g u)) • EuclideanSpace.single (1 : Fin 2) 1

private theorem measurable_signDiskCenter {g : ℝ → ℝ} (hg : Measurable g)
    (side : ℝ) : Measurable (signDiskCenter side g) :=
  (MeasurableSMul.measurable_smul_const _).comp
    (measurable_const.mul (measurable_signDiskRadius hg))

def signedDiskMeasure (side : ℝ) (g : ℝ → ℝ) (a b : ℝ) : ENNReal :=
  diskStackMeasure g (signDiskCenter side g) a b

def signedDiskVolume (side : ℝ) (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (signedDiskMeasure side g a b).toReal

theorem signed_disk_measure_lt_top {g : ℝ → ℝ} (hg : Measurable g)
    (side : ℝ) {a b : ℝ} (hi : IntegrableOn (fun u => max (g u) 0) (Icc a b)) :
    signedDiskMeasure side g a b < ⊤ := by
  rw [signedDiskMeasure, disk_stack_measure_eq hg (measurable_signDiskCenter hg side)]
  exact hi.setLIntegral_lt_top

theorem signed_disk_volume_eq {g : ℝ → ℝ} (hg : Measurable g) (side a b : ℝ) :
    signedDiskVolume side g a b = ∫ u in Icc a b, max (g u) 0 :=
  disk_stack_volume_eq hg (measurable_signDiskCenter hg side) a b

/-- The finite-volume formula when a constant box score is normalized by
the half-line factor exp(-u/2). -/
theorem signed_volume_exp_cell (side value : ℝ) {a b : ℝ} (hab : a ≤ b) :
    signedDiskVolume side (fun u => value * Real.exp (-(1 / 2 : ℝ) * u)) a b =
      2 * max value 0 * (Real.exp (-(1 / 2 : ℝ) * a) - Real.exp (-(1 / 2 : ℝ) * b)) := by
  rw [signed_disk_volume_eq (by fun_prop)]
  have hm (u : ℝ) :
      max (value * Real.exp (-(1 / 2 : ℝ) * u)) 0 =
        max value 0 * Real.exp (-(1 / 2 : ℝ) * u) := by
    by_cases hv : 0 ≤ value
    · rw [max_eq_left hv, max_eq_left (mul_nonneg hv (Real.exp_pos _).le)]
    · have h' := (lt_of_not_ge hv).le
      rw [max_eq_right h', max_eq_right (mul_nonpos_of_nonpos_of_nonneg h' (Real.exp_pos _).le),
        zero_mul]
  simp_rw [hm]
  rw [MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => -2 * Real.exp (-(1 / 2 : ℝ) * t))
      (Real.exp (-(1 / 2 : ℝ) * u)) u := by
    have h := (((hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))).exp).const_mul (-2)
    convert h using 1
    all_goals simp only [id_eq]
    all_goals ring
  have hi : IntervalIntegrable (fun u => Real.exp (-(1 / 2 : ℝ) * u)) volume a b :=
    (show Continuous (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u)) by fun_prop).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi]
  ring

end

end PrimeHorn

#print axioms PrimeHorn.sign_disk_area
#print axioms PrimeHorn.signed_disk_areas_recover
#print axioms PrimeHorn.constant_weight_angular_rate
#print axioms PrimeHorn.disk_stack_measure_eq
#print axioms PrimeHorn.disk_stack_volume_eq
#print axioms PrimeHorn.signed_disk_measure_lt_top
#print axioms PrimeHorn.signed_disk_volume_eq
#print axioms PrimeHorn.signed_volume_exp_cell
