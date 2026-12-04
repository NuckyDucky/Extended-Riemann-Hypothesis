import PrimeHornOrderedPath

namespace PrimeHorn

open FieldTarget Finset MeasureTheory Set
open SuperZetaResearch.LiuComparison

noncomputable section

/-- The excess paid when blocks with different smaller sides are joined. -/
def joinCost {ι : Type*} (s : Finset ι) (d : ι → ℝ) : ℝ :=
  min (∑ j ∈ s, max (d j) 0) (∑ j ∈ s, max (-d j) 0)

def posBlock (a b : ℝ) := signedDiskVolume 1 exactTraceReading a b
def negBlock (a b : ℝ) := signedDiskVolume (-1) (fun u => -exactTraceReading u) a b

theorem sextic_side_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (habs : ∀ u, |g u| = |exactTraceReading u|) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u => max (g u) 0) (Ioc a b) := by
  obtain ⟨C, hC⟩ := discriminant23_classFactor_primeWindow_poleData.growth
  have hc : Continuous (fun u : ℝ => C * Real.exp (2*u)) := by fun_prop
  refine Integrable.mono' (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.max measurable_const).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Ioc).2
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  calc
    max (g u) 0 ≤ |g u| := max_le (le_abs_self _) (abs_nonneg _)
    _ = _ := habs u
    _ ≤ _ := by rw [exactTraceReading_eq]; exact hC u (ha.trans hu.1.le)

private theorem side_partition (side : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (habs : ∀ u, |g u| = |exactTraceReading u|)
    (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0) (m : ℕ) :
    signedDiskVolume side g (t 0) (t m) =
      ∑ j ∈ range m, signedDiskVolume side g (t j) (t (j + 1)) := by
  have hInt (j : ℕ) : IntervalIntegrable (fun u => max (g u) 0) volume (t j) (t (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht j.le_succ)]
    exact sextic_side_integrable hg habs (h0.trans (ht (Nat.zero_le j)))
  have hForm {a b : ℝ} (hab : a ≤ b) :
      signedDiskVolume side g a b = ∫ u in a..b, max (g u) 0 := by
    rw [signed_disk_volume_eq hg, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [hForm (ht (Nat.zero_le m)), ← intervalIntegral.sum_integral_adjacent_intervals
    (a := t) (n := m) (fun j _ => hInt j)]
  exact sum_congr rfl fun j _ => (hForm (ht j.le_succ)).symm

/-- Full-window volume, with the extra term computed entirely by decoding
successive quaternion marks at the primes. -/
theorem sextic_partition_min_eq (places : PlaceChoices) (t : ℕ → ℝ) (ht : Monotone t)
    (h0 : 0 ≤ t 0) (m N : ℕ) (hN : Real.exp (t m) < (N : ℝ)) :
    min (posBlock (t 0) (t m)) (negBlock (t 0) (t m)) =
      (∑ j ∈ range m, min (posBlock (t j) (t (j+1))) (negBlock (t j) (t (j+1)))) +
      joinCost (range m) (fun j => paintedBlockNet (paintedPath (sexticStep places))
        N (t j) (t (j+1))) := by
  have hStep (j : ℕ) (hj : j ∈ range m) := paintedBlockNet_eq_volumes places
    (a := t j) (b := t (j+1)) ((Real.exp_le_exp.mpr (ht (mem_range.mp hj))).trans_lt hN)
  unfold posBlock negBlock
  rw [side_partition 1 sextic_reading_measurable (fun _ => rfl) t ht h0 m,
    side_partition (-1) (g := fun u => -exactTraceReading u)
      sextic_reading_measurable.neg (fun u => abs_neg _) t ht h0 m,
    min_sum_eq_sum_min_add_excess]
  congr 1
  unfold joinCost
  congr 1
  · exact sum_congr rfl fun j hj => congrArg (fun d : ℝ => max d 0) (hStep j hj).symm
  · exact sum_congr rfl fun j hj => by
      simpa only [neg_sub] using congrArg (fun d : ℝ => max (-d) 0) (hStep j hj).symm


end
end PrimeHorn

#print axioms PrimeHorn.sextic_partition_min_eq
