import HelixSilentSeries

/-! Grids with at least one observable difference. Their series has one
more zeta factor, with a local correction at 3. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census

def active (ps : List ℕ) (N : ℕ) := grids ps N \ silent ps N

theorem active_iff (ps : List ℕ) (N : ℕ) (g : GridRead ps.length) :
    g ∈ active ps N ↔ g ∈ grids ps N ∧ ∃ k, (g k).1 ≠ (g k).2 := by
  simp [active,silent]

theorem active_count {ps : List ℕ} (hi : independent ps) {N : ℕ} (hN : 0 < N) :
    ((active ps N).ncard : ℂ) = (grids ps N).ncard - ((silent ps N).ncard : ℂ) := by
  have hf : (grids ps N).Finite := by
    rw [grids_image hi hN]
    exact (finite_marks _ hN).image _
  have hm : silent ps N ⊆ grids ps N := fun _ h => h.1
  rw [active, Set.ncard_sdiff hm (hf.subset hm), Nat.cast_sub (Set.ncard_le_ncard hm hf)]

def activeFormula (d : ℕ) (s : ℂ) := (1 - 1/(3:ℂ)^s) * riemannZeta s ^ (d+2)

theorem split_formula (d : ℕ) (s : ℂ) :
    seriesFormula d s - silentFormula d s = activeFormula d s := by
  unfold seriesFormula silentFormula activeFormula colorFactor
  rw [pow_succ _ (d+1)]
  ring

theorem active_series {ps : List ℕ} (hi : independent ps) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => ((active ps n).ncard : ℂ)) s (activeFormula ps.length s) := by
  rw [← split_formula]
  refine (LSeriesHasSum_congr _ _ ?_).mpr ((grid_series hi hs).sub (silent_series hi hs))
  intro n hn
  exact active_count hi (Nat.pos_of_ne_zero hn)

/-- This factorization extends through every simultaneous zero. -/
theorem active_by_silent (d : ℕ) (s : ℂ) :
    activeFormula d s = silentFormula d s * ((3:ℂ)^s - 1) * riemannZeta s := by
  have ht : (3:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  unfold activeFormula silentFormula
  rw [pow_succ _ (d+1)]
  field_simp

#print axioms active_iff
#print axioms active_count
#print axioms active_series
#print axioms active_by_silent
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
