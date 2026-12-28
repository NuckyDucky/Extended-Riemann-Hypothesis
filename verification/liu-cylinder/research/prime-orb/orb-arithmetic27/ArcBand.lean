import ArcCover

/-! ## Log volume of a band, allowing touching endpoints -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
variable {q : ℕ} {P : ScaleParams}

def logs (B : Band) := exp ⁻¹' B.carrier

lemma logs_measurable (B : Band) : MeasurableSet (logs B) :=
  B.isCompact.measurableSet.preimage continuous_exp.measurable

lemma logLength_nonneg (B : Band) : 0 ≤ B.logLength :=
  Finset.sum_nonneg fun i hi => sub_nonneg.mpr
    (log_le_log (B.pos i hi) (B.lt i hi).le)

theorem volume_logs (B : Band) : volume (logs B) = ENNReal.ofReal B.logLength := by
  let R := fun i : ℝ × ℝ => Set.Icc (log i.1) (log i.2)
  let U := fun i : ℝ × ℝ => Set.Ioc (log i.1) (log i.2)
  have dis : (B.intervals : Set (ℝ × ℝ)).PairwiseDisjoint U := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases B.separated i hi j hj hne with h|h
    · exact hz.1.not_ge (hy.2.trans (log_le_log ((B.pos i hi).trans (B.lt i hi)) h))
    · exact hy.1.not_ge (hz.2.trans (log_le_log ((B.pos j hj).trans (B.lt j hj)) h))
  have eq : logs B = ⋃ i ∈ B.intervals, R i := by
    ext x
    simp only [logs,Set.mem_preimage,Band.mem_carrier,Set.mem_iUnion,exists_prop]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [Set.mem_Icc,← log_le_iff_le_exp (B.pos i hi),
      ← le_log_iff_exp_le ((B.pos i hi).trans (B.lt i hi))]
    rfl
  have sh : (⋃ i ∈ B.intervals, U i) ⊆ logs B := by
    rw [eq]
    exact Set.iUnion₂_mono fun _ _ => Set.Ioc_subset_Icc_self
  rw [Band.logLength,ENNReal.ofReal_sum_of_nonneg
    (fun i hi => sub_nonneg.mpr (log_le_log (B.pos i hi) (B.lt i hi).le))]
  apply le_antisymm
  · rw [eq]
    simpa only [R,Real.volume_Icc] using measure_biUnion_finset_le (μ := volume) B.intervals R
  · have hh := measure_mono (μ := volume) sh
    rw [measure_biUnion_finset dis (fun i _ => measurableSet_Ioc)] at hh
    simpa only [U,Real.volume_Ioc] using hh

def missing (s : Scale q P) := logs s.L \ logs s.core

theorem missing_le (s : Scale q P) :
    volume (missing s) ≤ ENNReal.ofReal (1/(s.m:ℝ)^3) := by
  have sub : logs s.core ⊆ logs s.L := Set.preimage_mono s.regL.core_subset
  rw [missing,measure_sdiff sub (logs_measurable _).nullMeasurableSet
    (by rw [volume_logs]; exact ENNReal.ofReal_ne_top),volume_logs,volume_logs,
    ← ENNReal.ofReal_sub _ (logLength_nonneg s.core),s.regL.fundamental.length]
  exact ENNReal.ofReal_le_ofReal (by linarith only [s.regL.core_length])

#print axioms volume_logs
#print axioms missing_le
end OrbArithmetic.Points
