import CylinderShiftedMass

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset Set MeasureTheory
noncomputable section

def activeLo (u : ℝ) : ℕ := ⌈Real.exp u / 2⌉₊
def activeHi (u : ℝ) : ℕ := ⌈Real.exp u⌉₊

theorem active_indices (p : ℕ) (u : ℝ) :
    u ∈ Set.Ioc (Real.log p) (Real.log (2*(p:ℝ))) ↔
      p ∈ Finset.Ico (activeLo u) (activeHi u) := by
  by_cases hzero : p = 0
  · subst p
    have hpos := Real.exp_pos u
    constructor
    · intro h
      simp only [Set.mem_Ioc, Nat.cast_zero, mul_zero, Real.log_zero] at h
      exact (not_lt_of_ge h.2 h.1).elim
    · intro h
      have hl := (Finset.mem_Ico.mp h).1
      have he : Real.exp u / 2 ≤ (0:ℝ) := by
        simpa only [Nat.cast_zero] using (Nat.ceil_le.mp hl)
      linarith
  · have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
    have hp2 : 0 < 2*(p:ℝ) := by positivity
    simp only [Set.mem_Ioc, Real.log_lt_iff_lt_exp hp, Real.le_log_iff_exp_le hp2,
      Finset.mem_Ico, activeLo, activeHi, Nat.ceil_le, Nat.lt_ceil]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨by linarith,h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h2,by linarith⟩

theorem active_order (u : ℝ) : activeLo u ≤ activeHi u := by
  apply Nat.ceil_le.mpr
  have h : Real.exp u / 2 ≤ Real.exp u := by linarith [Real.exp_pos u]
  exact h.trans (Nat.le_ceil _)

theorem active_filter {N : ℕ} {u : ℝ} (hN : Real.exp u < N) :
    (range N).filter (fun p => p ∈ Finset.Ico (activeLo u) (activeHi u)) =
      Finset.Ico (activeLo u) (activeHi u) := by
  have hh : activeHi u ≤ N := Nat.ceil_le.mpr hN.le
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The actual active prime intervals, including entry and exit conventions. -/
theorem active_shifted_mass (N : ℕ) (s u : ℝ) :
    (∑ p ∈ Finset.Ico (activeLo u) (activeHi u),
      ∑ q ∈ Finset.Ico (activeLo u) (activeHi u), (shiftedAllocation N s).amount p q) =
      mass (massPrefix positiveWeight (activeLo u)) (massPrefix positiveWeight (activeHi u))
        (translatedPrefix negativeWeight s (activeLo u))
        (translatedPrefix negativeWeight s (activeHi u)) := by
  have h := active_rectangle (massPrefix positiveWeight) (translatedPrefix negativeWeight s)
    (prefix_mono positiveWeight (fun _p => le_max_right _ _))
    (translated_mono negativeWeight (fun _p => le_max_right _ _) s)
    (activeLo u) (activeHi u - activeLo u) (activeLo u) (activeHi u - activeLo u)
  have he : activeLo u + (activeHi u - activeLo u) = activeHi u := by
    have := active_order u
    omega
  simp only [he] at h
  simp_rw [Finset.sum_Ico_eq_sum_range]
  exact h

def pairedPulse {N : ℕ} (A : Allocation N) (u : ℝ) : ℝ :=
  ∑ p ∈ range N, ∑ q ∈ range N,
    primePulse (max (Real.log p) (Real.log q))
      (min (Real.log (2*(p:ℝ))) (Real.log (2*(q:ℝ)))) (A.amount p q) u

theorem paired_pulse_pointwise {N : ℕ} (A : Allocation N) (u : ℝ) (hN : Real.exp u < N) :
    pairedPulse A u =
      (∑ p ∈ Finset.Ico (activeLo u) (activeHi u),
        ∑ q ∈ Finset.Ico (activeLo u) (activeHi u), A.amount p q) *
        Real.exp (-(1/2:ℝ)*u) := by
  let I := Finset.Ico (activeLo u) (activeHi u)
  let k := Real.exp (-(1/2:ℝ)*u)
  have hs : (range N).filter (fun p => p ∈ I) = I := active_filter hN
  have ht (p q : ℕ) :
      primePulse (max (Real.log p) (Real.log q))
        (min (Real.log (2*(p:ℝ))) (Real.log (2*(q:ℝ)))) (A.amount p q) u =
        if p ∈ I ∧ q ∈ I then A.amount p q * k else 0 := by
    have hm : u ∈ Set.Ioc (max (Real.log p) (Real.log q))
        (min (Real.log (2*(p:ℝ))) (Real.log (2*(q:ℝ)))) ↔ p ∈ I ∧ q ∈ I := by
      change _ ↔ p ∈ Finset.Ico (activeLo u) (activeHi u) ∧
        q ∈ Finset.Ico (activeLo u) (activeHi u)
      rw [← active_indices p u, ← active_indices q u]
      simp only [Set.mem_Ioc, max_lt_iff, le_min_iff]
      tauto
    by_cases h : p ∈ I ∧ q ∈ I
    · rw [ite_eq_left h]
      exact Set.indicator_of_mem (hm.mpr h) _
    · rw [ite_eq_right h]
      exact Set.indicator_of_notMem (fun hu => h (hm.mp hu)) _
  have hi (p : ℕ) :
      (∑ q ∈ range N, if p ∈ I ∧ q ∈ I then A.amount p q * k else 0) =
        if p ∈ I then ∑ q ∈ I, A.amount p q * k else 0 := by
    by_cases hp : p ∈ I
    · simp only [hp, true_and, ite_true]
      rw [← sum_filter, hs]
    · simp [hp]
  unfold pairedPulse
  simp_rw [ht, hi]
  rw [← sum_filter, hs]
  simp only [Finset.sum_mul, I, k]

theorem shifted_pulse_pointwise {N : ℕ} (s u : ℝ) (hN : Real.exp u < N) :
    pairedPulse (shiftedAllocation N s) u =
      mass (massPrefix positiveWeight (activeLo u)) (massPrefix positiveWeight (activeHi u))
        (translatedPrefix negativeWeight s (activeLo u))
        (translatedPrefix negativeWeight s (activeHi u)) * Real.exp (-(1/2:ℝ)*u) := by
  rw [paired_pulse_pointwise _ _ hN, active_shifted_mass]

private theorem pulse_integrable (a b l r w : ℝ) :
    IntegrableOn (primePulse l r w) (Set.Ioc a b) := by
  apply IntegrableOn.indicator _ measurableSet_Ioc
  have hc : Continuous (fun u : ℝ => w * Real.exp (-(1/2:ℝ)*u)) := by fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem paired_pulse_integral {N : ℕ} (A : Allocation N) (a b : ℝ) :
    (∫ u in Set.Ioc a b, pairedPulse A u) = overlap A a b := by
  unfold pairedPulse overlap
  rw [integral_finsetSum _ (fun _p _ => integrable_finsetSum _ fun _q _ => pulse_integrable ..)]
  exact sum_congr rfl fun _p _ => pulse_sum_integral_eq (range N) a b _ _ _

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.active_indices
#print axioms PrimeHorn.PrimePair.active_order
#print axioms PrimeHorn.PrimePair.active_filter
#print axioms PrimeHorn.PrimePair.active_shifted_mass
#print axioms PrimeHorn.PrimePair.paired_pulse_pointwise
#print axioms PrimeHorn.PrimePair.shifted_pulse_pointwise
#print axioms PrimeHorn.PrimePair.paired_pulse_integral
