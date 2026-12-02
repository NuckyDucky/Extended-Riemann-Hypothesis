import PrimeHornRankArrivals

namespace PrimeHorn

open MeasureTheory Finset

noncomputable section

/-- The normalization of the logarithmic integral used for class counts. -/
def rankLi (x : ℝ) := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

private theorem invLogIntegrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply (continuousOn_id.log ?_).inv₀
  · intro t ht
    exact (Real.log_pos (by linarith [ht.1] : 1 < t)).ne'
  · intro t ht
    change t ≠ 0
    linarith [ht.1]

theorem rankLi_growth {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    (b-a)/Real.log (2*a) ≤ rankLi b - rankLi a := by
  have hInt := invLogIntegrable ha hab
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (invLogIntegrable (by norm_num : (2:ℝ) ≤ 2) ha) hInt
  change rankLi a + _ = rankLi b at hAdd
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := (Real.log (2*a))⁻¹) (μ := volume)) hInt
    (fun t ht => inv_anti₀ (Real.log_pos (by linarith [ht.1] : 1 < t))
      (Real.log_le_log (by linarith [ht.1]) (ht.2.trans hb)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [div_eq_mul_inv]
  linarith

/-- Counts at m and m+h with common error E clear both frozen ranks when
h covers 9 E log(2m). The analytic counting input stays visible. -/
theorem sextic_rank_deadline_of_Li_error (P : PlaceChoices) {m h : ℕ} {E : ℝ}
    (hm : 2 ≤ m) (hh : h ≤ m)
    (hc : ∀ x ∈ ({m,m+h} : Finset ℕ), |(traceCount P (-1) x : ℝ)-rankLi x/3| ≤ E)
    (hg : ∀ x ∈ ({m,m+h} : Finset ℕ), |(traceCount P 2 x : ℝ)-rankLi x/6| ≤ E)
    (hsize : 9*E*Real.log (2*(m:ℝ)) ≤ h) : ranksCaughtUp P m h := by
  have ha : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : (h:ℝ) ≤ m := by exact_mod_cast hh
  have hpos : 0 < Real.log (2*(m:ℝ)) := Real.log_pos (by linarith)
  apply caughtUp_of_common_main_growth P m h (fun x => rankLi x) E hc hg
  push_cast
  have hgrowth := rankLi_growth (a := (m:ℝ)) (b := (m:ℝ)+h) ha
    (le_add_of_nonneg_right (Nat.cast_nonneg h)) (by linarith)
  simp only [add_sub_cancel_left] at hgrowth
  exact ((le_div_iff₀ hpos).2 hsize).trans hgrowth

end
end PrimeHorn

#print axioms PrimeHorn.rankLi_growth
#print axioms PrimeHorn.sextic_rank_deadline_of_Li_error
