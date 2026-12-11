import SignedPrimePairCells

/-! Finite integral check for any signed prime labels. The same scaling is
used over the complete window, with its original clipped endpoints. -/

namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def energy (a : ℕ → ℝ) (U V : ℝ) : ℝ :=
  ∑ m ∈ cells U V, mass U V m * (score a m)^2

theorem scaled_young {l r c : ℝ} (hl : l ≤ r) (hc : 0 < c) (s : ℝ) :
    max s 0 / (1/2 : ℝ) * (Real.exp (-(1/2:ℝ)*l) - Real.exp (-(1/2:ℝ)*r)) ≤
    c * ((r-l)/2) + (Real.exp (-l) - Real.exp (-r)) * s^2 / c := by
  have h := mul_le_mul_of_nonneg_left (cell_young hl (s/c)) hc.le
  have hm : max (s/c) 0 = max s 0 / c := by
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg hs hc.le)]
    · rw [max_eq_left hs,max_eq_left (div_nonneg hs hc.le)]
  rw [hm] at h
  convert h using 1 <;> field_simp <;> ring

theorem area_of_energy (a : ℕ → ℝ) {U V c : ℝ}
    (hu : 0 ≤ U) (hv : U ≤ V) (hc : 0 < c) :
    positiveAreaCellSum (score a) (1/2) U V ≤ c * ((V-U)/2) + energy a U V / c := by
  unfold energy
  rw [← total_width hu hv, sum_div, mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun m hm => scaled_young (sub_nonneg.mp (clip_bounds hu hm).2.2.2) hc _

/-- Exact test used for the finite windows X=t^4 and Y=t^5. -/
theorem fourth_fifth_window (a : ℕ → ℝ) {t : ℝ} (ht : 1 ≤ t)
    (h : 3*Real.log t + energy a (Real.log (t^4)) (Real.log (t^5)) / 6 ≤ t) :
    positiveAreaCellSum (score a) (1/2) (Real.log (t^4)) (Real.log (t^5)) ≤
      Real.exp ((1/4:ℝ) * Real.log (t^4)) := by
  have h0 := Real.log_nonneg ht
  rw [Real.log_pow,Real.log_pow] at h ⊢
  norm_num at h ⊢
  have hp : 0 < t := by linarith
  rw [show (1/4:ℝ) * (4 * Real.log t) = Real.log t by ring,Real.exp_log hp]
  exact (area_of_energy a (by linarith : 0 ≤ 4*Real.log t)
    (by linarith : 4*Real.log t ≤ 5*Real.log t) (by norm_num : (0:ℝ) < 6)).trans (by linarith)

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.scaled_young
#print axioms FieldTarget.PrimePairs.area_of_energy
#print axioms FieldTarget.PrimePairs.fourth_fifth_window
