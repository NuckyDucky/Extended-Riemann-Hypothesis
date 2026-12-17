import LiuAverageTwoGrids
import LiuAverageParityTail

/-! A full-width rational rectangle and a finite-cutoff criterion for
the remaining rectangles. Every result uses the parity step itself. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Finset SuperZeta.RelativeSeries

theorem parity_transform_ne_iff (w : ℂ) :
    liuTransform (w-1) ≠ 0 ↔ parityIntegral w ≠ 0 := by
  rw [liuTransform_eq,ne_eq,div_eq_zero_iff,or_iff_left log_two_ne]

theorem grids_low {s : ℂ} (hs : 1/4 ≤ s.re) (ht : |s.im| ≤ 3/8) :
    integerSeries s ≠ relative s := by
  have hr : (2*s).re = 2*s.re := by simp [two_mul]
  have hi : (2*s).im = 2*s.im := by simp [two_mul]
  have h : parityIntegral (2*s) ≠ 0 := by
    apply parity_integral_low (by linarith)
    rw [hi,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have he := (liu_zero_iff_grids (by linarith : 0 < (2*s).re)).not.mp
    ((parity_transform_ne_iff _).mpr h)
  rwa [show 2*s/2 = s by ring] at he

theorem rational_low_free {w : ℂ} (hw : 1/2 ≤ w.re) (ht : |w.im| ≤ 3/4) :
    poleRemoved w ≠ 0 := by
  by_cases he : w = 1
  · simp [he,poleRemoved]
  rw [poleRemoved,Function.update_of_ne he]
  refine mul_ne_zero (sub_ne_zero.mpr he) ?_
  rcases lt_or_ge w.re 1 with h | h
  · exact (liu_zero_iff_zeta (by linarith) h).not.mp
      ((parity_transform_ne_iff _).mpr (parity_integral_low hw ht))
  · exact riemannZeta_ne_zero_of_one_le_re h

theorem rational_low_rectangle {a : ℝ} (ha : 0 < a) :
    extendsOn rational (1/2) a (3/4) := by
  apply rational_extends ha
  intro z hz
  apply rational_low_free
  · rw [Complex.add_re,Complex.one_re]
    linarith [show -(1/2) ≤ z.re from hz.1.1]
  · rw [Complex.add_im,Complex.one_im, zero_add,abs_le]
    exact hz.2

theorem parity_radius_mono {w : ℂ} (hw : 0 < w.re) {a b : ℝ} (h : a ≤ b) :
    parityRadius w b ≤ parityRadius w a := by
  unfold parityRadius
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))) hw.le) (norm_nonneg _)

theorem parity_large_prefix {w : ℂ} (hw : 0 < w.re) (hi : parityIntegral w ≠ 0) :
    ∃ N : ℕ, 3 * parityRadius w (parityCut (2*N)) < ‖parityCenter w (parityCut (2*N))‖ := by
  have hn : 0 < ‖2*w*parityIntegral w‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (by intro he; simp [he] at hw)) hi)
  obtain ⟨N,hN⟩ := ((parity_radius_zero hw).eventually
    (gt_mem_nhds (show (0:ℝ)< ‖2*w*parityIntegral w‖/4 by positivity))).exists
  refine ⟨N,?_⟩
  change parityRadius w (parityCut (2*N)) < ‖2*w*parityIntegral w‖/4 at hN
  linarith only [hN,parity_disk hw (parityCut_nonneg (2*N)),
    norm_sub_norm_le (2*w*parityIntegral w) (parityCenter w (parityCut (2*N)))]

theorem parity_following {w : ℂ} (hw : 0 < w.re) {N M : ℕ} (hNM : N ≤ M)
    (hn : 3 * parityRadius w (parityCut (2*N)) < ‖parityCenter w (parityCut (2*N))‖) :
    parityRadius w (parityCut (2*M)) < ‖parityCenter w (parityCut (2*M))‖ := by
  have h := parity_disk hw (parityCut_nonneg (2*N))
  rw [norm_sub_rev] at h
  linarith only [hn,h,parity_disk hw (parityCut_nonneg (2*M)),
    parity_radius_mono hw (parityCut_mono (Nat.mul_le_mul_left 2 hNM)),
    norm_sub_norm_le (parityCenter w (parityCut (2*N))) (2*w*parityIntegral w),
    norm_sub_norm_le (2*w*parityIntegral w) (parityCenter w (parityCut (2*M)))]

theorem parity_near {w : ℂ} (hw : 0 < w.re) {N : ℕ}
    (hn : 3 * parityRadius w (parityCut (2*N)) < ‖parityCenter w (parityCut (2*N))‖) :
    ∀ᶠ z : ℂ in 𝓝 w, ∀ M ≥ N,
      parityRadius z (parityCut (2*M)) < ‖parityCenter z (parityCut (2*M))‖ := by
  let C (z : ℂ) := 2 * (∑ n ∈ range N, parityPair z n) +
    Complex.exp (-z * parityCut (2*N))
  have hc : ContinuousAt (fun z => ‖C z‖) w := by
    unfold C parityPair
    fun_prop
  have hr : ContinuousAt (fun z => 3 * parityRadius z (parityCut (2*N))) w := by
    unfold parityRadius
    have := hw.ne'
    fun_prop
  have hlt : 3 * parityRadius w (parityCut (2*N)) < ‖C w‖ := by
    rwa [parity_center_even hw] at hn
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hw),
    hr.eventually_lt hc hlt] with z hz hz' M hm
  exact parity_following hz hm (by rw [parity_center_even hz]; exact hz')

theorem parity_compact_iff {S : Set ℂ} (hc : IsCompact S) (hs : ∀ w ∈ S, 0 < w.re) :
    (∀ w ∈ S, parityIntegral w ≠ 0) ↔
    ∃ N : ℕ, ∀ w ∈ S, parityRadius w (parityCut (2*N)) < ‖parityCenter w (parityCut (2*N))‖ := by
  constructor
  · intro hi
    let P (s : Set ℂ) : Prop := ∃ N : ℕ, ∀ w ∈ s, ∀ M ≥ N,
      parityRadius w (parityCut (2*M)) < ‖parityCenter w (parityCut (2*M))‖
    have h : P S := by
      refine hc.induction_on (p:=P) ⟨0,by simp⟩ ?_ ?_ ?_
      · rintro s t hst ⟨N,hN⟩
        exact ⟨N,fun w hw => hN w (hst hw)⟩
      · rintro s t ⟨N,hN⟩ ⟨L,hL⟩
        refine ⟨max N L,?_⟩
        rintro w (hw|hw) M hm
        · exact hN w hw M (le_trans (le_max_left _ _) hm)
        · exact hL w hw M (le_trans (le_max_right _ _) hm)
      · intro w hw
        obtain ⟨N,hN⟩ := parity_large_prefix (hs w hw) (hi w hw)
        exact ⟨_,mem_nhdsWithin_of_mem_nhds (parity_near (hs w hw) hN),N,
          fun _ hx => hx⟩
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun w hw => hN w hw N le_rfl⟩
  · rintro ⟨N,hN⟩ w hw
    exact (parity_finite_iff (hs w hw)).mpr ⟨N,hN w hw⟩

theorem rational_finite_iff :
    rectangles ℚ ↔ ∀ a b H : ℝ, 1/2 < a → b < 1 → 0 < H →
      ∃ N : ℕ, ∀ w ∈ Complex.reProdIm (Set.Icc a b) (Set.Icc (-H) H),
        parityRadius w (parityCut (2*N)) <
          ‖2 * (∑ n ∈ range N, parityPair w n) + Complex.exp (-w * parityCut (2*N))‖ := by
  rw [rational_iff_liu]
  constructor
  · intro h a b H ha hb _
    have hc : IsCompact (Complex.reProdIm (Set.Icc a b) (Set.Icc (-H) H)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hs : ∀ w ∈ Complex.reProdIm (Set.Icc a b) (Set.Icc (-H) H), 0 < w.re :=
      fun w hw => lt_of_lt_of_le (by linarith : 0 < a) hw.1.1
    obtain ⟨N,hN⟩ := (parity_compact_iff hc hs).mp fun w hw =>
      (parity_transform_ne_iff _).mp (h w (lt_of_lt_of_le ha hw.1.1) (lt_of_le_of_lt hw.1.2 hb))
    exact ⟨N,fun w hw => by rw [← parity_center_even (hs w hw)]; exact hN w hw⟩
  · intro h w hw hu
    obtain ⟨N,hN⟩ := h w.re w.re (|w.im|+1) hw hu (by positivity)
    have he : w ∈ Complex.reProdIm (Set.Icc w.re w.re) (Set.Icc (-(|w.im|+1)) (|w.im|+1)) :=
      ⟨⟨le_rfl,le_rfl⟩,abs_le.mp (by linarith)⟩
    have hp : 0 < w.re := by linarith
    apply (parity_transform_ne_iff w).mpr
    exact (parity_finite_iff hp).mpr ⟨N,by rw [parity_center_even hp]; exact hN w he⟩

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.grids_low
#print axioms FieldTarget.LiuAverage.rational_low_rectangle
#print axioms FieldTarget.LiuAverage.parity_following
#print axioms FieldTarget.LiuAverage.parity_compact_iff
#print axioms FieldTarget.LiuAverage.rational_finite_iff
