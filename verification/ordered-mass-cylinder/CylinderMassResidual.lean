import CylinderMassPulse
import CylinderPaintedMass

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset Set MeasureTheory
noncomputable section

def sidePulse (N : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ p ∈ range N, primePulse (Real.log p) (Real.log (2*(p:ℝ))) (w p) u

theorem active_width (w : ℕ → ℝ) (u : ℝ) :
    (∑ p ∈ Finset.Ico (activeLo u) (activeHi u), w p) =
      massPrefix w (activeHi u) - massPrefix w (activeLo u) := by
  have h := Finset.sum_range_add_sum_Ico w (active_order u)
  unfold massPrefix
  linarith

theorem side_pulse_pointwise {N : ℕ} (w : ℕ → ℝ) (u : ℝ)
    (hN : Real.exp u < N) :
    sidePulse N w u =
      (massPrefix w (activeHi u) - massPrefix w (activeLo u)) *
        Real.exp (-(1/2:ℝ)*u) := by
  let I := Finset.Ico (activeLo u) (activeHi u)
  let k := Real.exp (-(1/2:ℝ)*u)
  have hs : (range N).filter (fun p => p ∈ I) = I := active_filter hN
  have ht (p : ℕ) :
      primePulse (Real.log p) (Real.log (2*(p:ℝ))) (w p) u =
        if p ∈ I then w p*k else 0 := by
    by_cases hp : p ∈ I
    · rw [ite_eq_left hp]
      exact Set.indicator_of_mem ((active_indices p u).mpr hp) _
    · rw [ite_eq_right hp]
      exact Set.indicator_of_notMem (fun hu => hp ((active_indices p u).mp hu)) _
  unfold sidePulse
  simp_rw [ht]
  rw [← Finset.sum_filter, hs, ← Finset.sum_mul]
  change (∑ p ∈ Finset.Ico (activeLo u) (activeHi u), w p) * k = _
  rw [active_width]

private theorem single_pulse_integrable (a b l r w : ℝ) :
    IntegrableOn (primePulse l r w) (Set.Ioc a b) := by
  apply IntegrableOn.indicator _ measurableSet_Ioc
  have hc : Continuous (fun u : ℝ => w * Real.exp (-(1/2:ℝ)*u)) := by fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem side_pulse_integrable (N : ℕ) (w : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (sidePulse N w) (Set.Ioc a b) :=
  integrable_finsetSum _ fun _p _ => single_pulse_integrable ..

theorem pair_pulse_integrable {N : ℕ} (A : Allocation N) (a b : ℝ) :
    IntegrableOn (pairedPulse A) (Set.Ioc a b) :=
  integrable_finsetSum _ fun _p _ =>
    integrable_finsetSum _ fun _q _ => single_pulse_integrable ..

theorem side_pulse_integral (N : ℕ) (w : ℕ → ℝ) (a b : ℝ) :
    (∫ u in Set.Ioc a b, sidePulse N w u) = gross N w a b := by
  unfold sidePulse gross
  exact pulse_sum_integral_eq (range N) a b _ _ _

/-- The endpoint discrepancies are those of the original signed log mass,
with the same single translation at both ends. -/
def massDiscrepancy (s : ℝ) (n : ℕ) : ℝ :=
  massPrefix positiveWeight n - translatedPrefix negativeWeight s n

def shiftedGap (s u : ℝ) : ℝ :=
  gap (massPrefix positiveWeight (activeLo u))
      (massPrefix positiveWeight (activeHi u))
      (translatedPrefix negativeWeight s (activeLo u))
      (translatedPrefix negativeWeight s (activeHi u))

def endpointDefect (s u : ℝ) : ℝ :=
  (|massDiscrepancy s (activeLo u)| + |massDiscrepancy s (activeHi u)| -
      2*shiftedGap s u) * Real.exp (-(1/2:ℝ)*u)

/-- The finite residual at each cylinder position, recovered from actual
active prime mass coordinates. The gap term is retained, not estimated away. -/
theorem endpoint_defect_eq_pulses {N : ℕ} (s u : ℝ) (hN : Real.exp u < N) :
    sidePulse N positiveWeight u + sidePulse N negativeWeight u -
      2*pairedPulse (shiftedAllocation N s) u = endpointDefect s u := by
  rw [side_pulse_pointwise _ _ hN, side_pulse_pointwise _ _ hN,
    shifted_pulse_pointwise _ _ hN]
  have h := endpoint_identity
    (prefix_mono positiveWeight (fun _p => le_max_right _ _) (active_order u))
    (translated_mono negativeWeight (fun _p => le_max_right _ _) s (active_order u))
  have hwidth :
      massPrefix negativeWeight (activeHi u) - massPrefix negativeWeight (activeLo u) =
      translatedPrefix negativeWeight s (activeHi u) -
        translatedPrefix negativeWeight s (activeLo u) := by
    unfold translatedPrefix
    ring
  rw [hwidth]
  unfold endpointDefect massDiscrepancy shiftedGap
  rw [← add_mul, ← mul_assoc, ← sub_mul, h]

/-- Exact integrated residual of one fixed shifted allocation. This does not
assume a sign, a discrepancy rate, or a cofinal estimate. -/
theorem shifted_residual_integral {N : ℕ} (s a b : ℝ) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
      overlap (shiftedAllocation N s) a b =
    ((∫ u in Set.Ioc a b, endpointDefect s u) -
      |gross N positiveWeight a b - gross N negativeWeight a b|)/2 := by
  have hp := side_pulse_integrable N positiveWeight a b
  have hn := side_pulse_integrable N negativeWeight a b
  have hm := pair_pulse_integrable (shiftedAllocation N s) a b
  have hIntegral :
      (∫ u in Set.Ioc a b, endpointDefect s u) =
        gross N positiveWeight a b + gross N negativeWeight a b -
          2*overlap (shiftedAllocation N s) a b := by
    calc
      _ = ∫ u in Set.Ioc a b, sidePulse N positiveWeight u +
          sidePulse N negativeWeight u - 2*pairedPulse (shiftedAllocation N s) u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        exact (endpoint_defect_eq_pulses s u
          ((Real.exp_le_exp.mpr hu.2).trans_lt hN)).symm
      _ = (∫ u in Set.Ioc a b, sidePulse N positiveWeight u +
          sidePulse N negativeWeight u) -
          (∫ u in Set.Ioc a b, 2*pairedPulse (shiftedAllocation N s) u) := by
        exact integral_sub
          (f := fun u => sidePulse N positiveWeight u + sidePulse N negativeWeight u)
          (g := fun u => 2*pairedPulse (shiftedAllocation N s) u)
          (hp.add hn) (hm.const_mul 2)
      _ = _ := by
        rw [integral_add hp hn, integral_const_mul, side_pulse_integral,
          side_pulse_integral, paired_pulse_integral]
  rw [hIntegral]
  exact residual_identity _ _ _

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.active_width
#print axioms PrimeHorn.PrimePair.side_pulse_pointwise
#print axioms PrimeHorn.PrimePair.side_pulse_integrable
#print axioms PrimeHorn.PrimePair.pair_pulse_integrable
#print axioms PrimeHorn.PrimePair.side_pulse_integral
#print axioms PrimeHorn.PrimePair.endpoint_defect_eq_pulses
#print axioms PrimeHorn.PrimePair.shifted_residual_integral
