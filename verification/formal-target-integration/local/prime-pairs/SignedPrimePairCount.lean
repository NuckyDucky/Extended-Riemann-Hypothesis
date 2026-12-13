import SignedPrimePairPeaks

/-! Counting exceptional integer cutoffs is sufficient. No bound on the
height of an exceptional score beyond its elementary degree bound is assumed. -/
namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter
open scoped Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea
open private cellIndices_card from DedekindCenteredPrimeArea

noncomputable section

def peakCells (a : ℕ → ℝ) (H : ℕ) (U V : ℝ) :=
  (cells U V).filter (fun m => 0 < peak a H m)

theorem cell_width_times_index {U V : ℝ} (hu : 0 ≤ U) {m : ℕ} (hm : m ∈ cells U V) :
    width U V m * (m:ℝ) ≤ 1 := by
  obtain ⟨hm1,_,hl,_⟩ := clip_bounds hu hm
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm' : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hlog : (Real.log ((m+1:ℕ):ℝ) - Real.log (m:ℝ) + 1) * (m:ℝ) ≤ ((m+1:ℕ):ℝ) := by
    have h := Real.add_one_le_exp (Real.log ((m+1:ℕ):ℝ) - Real.log (m:ℝ))
    rw [Real.exp_sub,Real.exp_log hm',Real.exp_log hp] at h
    exact (le_div_iff₀ hp).mp h
  let l := clippedLogEndpoint U V m
  have hU : U ≤ l := le_max_left _ _
  change (max U (min V (Real.log ((m+1:ℕ):ℝ))) - l) * (m:ℝ) ≤ 1
  rcases le_total (min V (Real.log ((m+1:ℕ):ℝ))) U with h | h
  · rw [max_eq_left h]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) hp.le).trans zero_le_one
  · rw [max_eq_right h]
    have hsub := sub_le_sub (min_le_right V (Real.log ((m+1:ℕ):ℝ))) hl
    refine (mul_le_mul_of_nonneg_right hsub hp.le).trans ?_
    push_cast at hlog ⊢
    linarith only [hlog]

theorem cell_kernel_width {l r U : ℝ} (hul : U ≤ l) (hlr : l ≤ r) :
    (Real.exp (-(1/2:ℝ)*l) - Real.exp (-(1/2:ℝ)*r)) / (1/2:ℝ) ≤
      Real.exp (-U/2) * (r-l) := by
  have t := Real.add_one_le_exp (-(1/2:ℝ)*r - -(1/2:ℝ)*l)
  rw [Real.exp_sub] at t
  have h := (le_div_iff₀ (Real.exp_pos _)).mp t
  have he : Real.exp (-(1/2:ℝ)*l) ≤ Real.exp (-U/2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith only [h,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hlr)]

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem positive_score_le {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) {m : ℕ} (hm : m ∈ cells U V) :
    max (score (weight K L) m) 0 ≤ (m:ℝ) * (degreeSum K L * V) := by
  have hd : 0 ≤ degreeSum K L := by unfold degreeSum; positivity
  have hdv := mul_nonneg hd (hu.trans hv)
  refine max_le ?_ (mul_nonneg (Nat.cast_nonneg _) hdv)
  have hcard : ((shell m).card : ℝ) ≤ (m : ℝ) := by
    apply Nat.cast_le.mpr
    refine (card_filter_le _ _).trans ?_
    rw [cellIndices_card]
    exact Nat.sub_le _ _
  have hb (p : ℕ) (hp : p ∈ shell m) : weight K L p ≤ degreeSum K L * V := by
    have hpm := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
    have hpe := (mem_filter.mp hp).2
    have hl := (Real.log_le_log (Nat.cast_pos.mpr hpe.pos) (Nat.cast_le.mpr hpm)).trans
      (clip_bounds hu hm).2.1
    refine (le_abs_self _).trans ?_
    rw [weight, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
    exact mul_le_mul (mark_bound K L p) hl (Real.log_natCast_nonneg p) hd
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hdv

theorem peak_area_count (H : ℕ) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    positiveAreaCellSum (peak (weight K L) H) (1/2) U V ≤
    ((peakCells (weight K L) H U V).card:ℝ) * (Real.exp (-U/2) * (degreeSum K L * V)) := by
  let a := weight K L
  let R := Real.exp (-U/2) * (degreeSum K L * V)
  have hd : 0 ≤ degreeSum K L := by unfold degreeSum; positivity
  have hdv := mul_nonneg hd (hu.trans hv)
  have hr : 0 ≤ R := mul_nonneg (Real.exp_pos _).le hdv
  have hc : ∑ m ∈ cells U V, (if 0 < peak a H m then R else 0) =
      ((peakCells a H U V).card:ℝ) * R := by
    unfold peakCells
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  change positiveAreaCellSum (peak a H) (1/2) U V ≤ ((peakCells a H U V).card:ℝ) * R
  rw [← hc]
  refine sum_le_sum fun m hm => ?_
  by_cases h : 0 < peak a H m
  · rw [ite_eq_left h,max_eq_left h.le,div_mul_eq_mul_div,mul_div_assoc]
    have hp : peak a H m ≤ (m:ℝ) * (degreeSum K L * V) :=
      (sub_nonneg.mp (peak_bounds a H m).2.1).trans (positive_score_le K L hu hv hm)
    have hw := (clip_bounds hu hm).2.2.2
    have hul : U ≤ clippedLogEndpoint U V m := le_max_left _ _
    refine (mul_le_mul_of_nonneg_left (cell_kernel_width hul (sub_nonneg.mp hw)) h.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.exp_pos _).le hw)).trans ?_
    change (m:ℝ) * (degreeSum K L * V) * (Real.exp (-U/2) * width U V m) ≤ R
    calc
      _ = (width U V m * (m:ℝ)) * R := by dsimp [R]; ring
      _ ≤ R := mul_le_of_le_one_left hr (cell_width_times_index hu hm)
  · rw [ite_eq_right h,max_eq_right (le_of_not_gt h),zero_div,zero_mul]

def FewPeakCells (a : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    ((peakCells a ⌊Real.exp (κ*U)⌋₊ U ((1+δ)*U)).card:ℝ) ≤ Real.exp ((1/2+κ/2)*U)

theorem peaks_of_few_cells (h : FewPeakCells (weight K L)) : PeakBudget (weight K L) := by
  intro κ hk hk'
  obtain ⟨δ,hd,g⟩ := h κ hk hk'
  let D := degreeSum K L
  have lil : (fun U : ℝ => D*(1+δ)*U) =o[atTop] fun U => Real.exp (κ/2*U) := by
    simpa only [Real.rpow_natCast, pow_one] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(1 : ℕ)) (show 0 < κ/2 by positivity)).const_mul_left
        (D*(1+δ))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (lil.bound (by norm_num : (0:ℝ) < 1))
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hc⟩ := g (max t b)
  refine ⟨U,(le_max_left _ _).trans hU,hu,?_⟩
  let V := (1+δ)*U
  have hv : U ≤ V := by dsimp [V]; nlinarith [mul_nonneg hd.le hu]
  have hdv : 0 ≤ D*V := mul_nonneg (by dsimp [D,degreeSum]; positivity) (hu.trans hv)
  have hle : D*V ≤ Real.exp (κ/2*U) := by
    have h0 := hb U ((le_max_right _ _).trans hU)
    dsimp only [V]
    rw [← mul_assoc]
    exact (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h0)
  refine (peak_area_count K L _ hu hv).trans ?_
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le hdv) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.cell_width_times_index
#print axioms FieldTarget.PrimePairs.cell_kernel_width
#print axioms FieldTarget.PrimePairs.positive_score_le
#print axioms FieldTarget.PrimePairs.peak_area_count
#print axioms FieldTarget.PrimePairs.peaks_of_few_cells
