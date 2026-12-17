import LiuAreaScale

/-! The existing entire mixed-theta reading is symmetric about 1/2.
Pairing opposite offsets leaves a finite polynomial in the squared offset.
Uniform approximation is proved separately from the area hypothesis. -/
noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Set MeasureTheory Filter Topology ArtinPrimitiveRootsConjecture StripCover
open scoped NNReal ENNReal

variable (K : Type) [Field K] [NumberField K]

theorem reflects {z : ℂ} (hz : z ∈ right) :
    mixedThetaEntireReading K (1-z) = mixedThetaEntireReading K z := by
  obtain ⟨Z,hZ,hFE⟩ := exists_dedekind_continuation_with_functionalEquation K
  have hl := (by norm_num : (0:ℝ) < 1/2).trans hz.1
  have hu : z.re < 1 := hz.2
  have hl' : 0 < (1-z).re := by simpa using hu
  have hu' : (1-z).re < 1 := by simpa using hl
  unfold mixedThetaEntireReading
  rw [← mixedTheta_completion_eq_sub K hZ (1-z) hl' hu',
    ← mixedTheta_completion_eq_sub K hZ z hl hu, hFE _ hl hu]
  ring

def coefficients : FormalMultilinearSeries ℂ ℂ ℂ :=
  cauchyPowerSeries (mixedThetaEntireReading K) (1/2) ((1 : ℝ≥0) : ℝ)

def paired (m : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range m, ((z - 1/2)^2)^j * (coefficients K).coeff (2*j)

theorem even_terms (p : FormalMultilinearSeries ℂ ℂ ℂ) (x : ℂ) (m : ℕ) :
    p.partialSum (2*m) x + p.partialSum (2*m) (-x) =
    2 * ∑ j ∈ Finset.range m, (x^2)^j * p.coeff (2*j) := by
  unfold FormalMultilinearSeries.partialSum
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m+1) = 2*m+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ _ (2*m+1),
      Finset.sum_range_succ _ (2*m), Finset.sum_range_succ _ m]
    rw [pow_succ x (2*m), pow_succ (-x) (2*m), pow_mul, pow_mul, neg_sq]
    linear_combination ih

theorem paired_eq (m : ℕ) (z : ℂ) :
    (coefficients K).partialSum (2*m) (z-1/2) +
    (coefficients K).partialSum (2*m) ((1-z)-1/2) = 2 * paired K m z := by
  rw [show (1-z)-1/2 = -(z-1/2) by ring]
  exact even_terms _ _ _

theorem compact_approx {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hseries : HasFPowerSeriesOnBall f p (1/2) ∞)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ z ∈ rightBox n,
      ‖f z - p.partialSum (2*m) (z-1/2)‖ < t ∧
      ‖f (1-z) - p.partialSum (2*m) ((1-z)-1/2)‖ < t := by
  have hc : IsCompact (rightBox n) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn
    (f := fun z : ℂ => z - 1/2) (continuous_id.sub continuous_const).continuousOn
  let r : ℝ≥0 := ⟨|R|+1,by positivity⟩
  have hconv := hseries.tendstoUniformlyOn' (r' := r) ENNReal.coe_lt_top
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp hconv) t ht)
  refine ⟨M, ?_⟩
  intro m hm z hz
  have hr : ‖z-1/2‖ < (r:ℝ) :=
    lt_of_le_of_lt ((hR z hz).trans (le_abs_self R)) (lt_add_one _)
  have h₁ := hM (2*m) (by omega) z (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  have h₂ := hM (2*m) (by omega) (1-z) (Metric.mem_ball.mpr (by
    rw [dist_eq_norm, show (1-z)-1/2 = -(z-1/2) by ring, norm_neg]; exact hr))
  rw [dist_eq_norm] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem mean_close {a b c d : ℂ} {t : ℝ}
    (h₁ : ‖a-b‖ < t) (h₂ : ‖a-c‖ < t) (h : b+c = 2*d) :
    ‖a-d‖ < t := by
  have hs := (norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)
  rw [sub_add_sub_comm, h, ← two_mul, ← mul_sub, norm_mul, Complex.norm_ofNat] at hs
  linarith only [hs]

theorem series_full : HasFPowerSeriesOnBall (mixedThetaEntireReading K)
    (coefficients K) (1/2) ∞ :=
  (mixedThetaEntireReading_differentiable K).hasFPowerSeriesOnBall _
    (show (0:ℝ≥0) < 1 from one_pos)

theorem paired_approx (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ z ∈ rightBox n,
      ‖mixedThetaEntireReading K z - paired K m z‖ < t := by
  obtain ⟨M,hM⟩ := compact_approx (series_full K) n ht
  refine ⟨M, ?_⟩
  intro m hm z hz
  obtain ⟨h₁,h₂⟩ := hM m hm z hz
  rw [reflects K (rightBox_subset hz)] at h₂
  exact mean_close h₁ h₂ (paired_eq K m z)

/-- The threshold is fixed before asking for arbitrarily long finite sums.
Both signed readings must be small at the same point. -/
def PairedArea : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ, ∀ M : ℕ, ∃ m ≥ M,
    volume (hits (paired K m) (rightBox n) (2 * level k)) <
      ENNReal.ofReal (budget n (level k))

theorem paired_transfer {n m : ℕ} {t : ℝ}
    (herr : ∀ z ∈ rightBox n, ‖mixedThetaEntireReading K z - paired K m z‖ < t)
    (harea : volume (hits (paired K m) (rightBox n) (2*t)) < ENNReal.ofReal (budget n t)) :
    volume (hits (mixedThetaEntireReading K) (rightBox n) t) < ENNReal.ofReal (budget n t) := by
  refine lt_of_le_of_lt (measure_mono ?_) harea
  intro z hz
  have hr := (abs_re_le_norm _).trans_lt (herr z hz.1)
  have hi := (abs_im_le_norm _).trans_lt (herr z hz.1)
  rw [sub_re,abs_lt] at hr
  rw [sub_im,abs_lt] at hi
  exact ⟨hz.1,abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hz.2.1]),
    abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hz.2.2])⟩

theorem field_iff_paired :
    DedekindZetaRH K ↔ PairedArea K := by
  constructor
  · intro h N
    have hne := (thin_iff (mixedThetaEntireReading_differentiable K).differentiableOn).mp
      ((sparse_iff (mixedThetaEntireReading_differentiable K).differentiableOn).mp
        ((field_iff_sparse K).mp h))
    have hc : IsCompact (rightBox N) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨a,ha,hbound⟩ := hc.exists_forall_le'
      (mixedThetaEntireReading_differentiable K).continuous.continuousOn.norm
      (a := 0) (fun z hz => norm_pos_iff.mpr (hne z (rightBox_subset hz)))
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < a/5 by positivity)
      (show (1/2 : ℝ) < 1 by norm_num)
    change level k < a/5 at hk
    obtain ⟨M,hM⟩ := paired_approx K N (level_pos k)
    refine ⟨N,le_rfl,k,?_⟩
    intro L
    let m := max M L
    refine ⟨m,le_max_right _ _,?_⟩
    have he : hits (paired K m) (rightBox N) (2 * level k) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      have h₁ := hM m (le_max_left _ _) z hz.1
      have h₃ := norm_add_le (mixedThetaEntireReading K z - paired K m z) (paired K m z)
      rw [sub_add_cancel] at h₃
      linarith [hbound z hz.1, norm_le_abs_re_add_abs_im (paired K m z),hz.2.1,hz.2.2]
    rw [he,measure_empty]
    exact ENNReal.ofReal_pos.mpr (budget_pos N (level_pos k))
  · intro h
    apply (field_iff_sparse K).mpr
    intro N
    obtain ⟨n,hn,k,hk⟩ := h N
    obtain ⟨M,hM⟩ := paired_approx K n (level_pos k)
    obtain ⟨m,hm,ha⟩ := hk M
    exact ⟨n,hn,k,paired_transfer K (hM m hm) ha⟩

end FieldTarget.AreaReview.Scale
end
#print axioms FieldTarget.AreaReview.Scale.paired_approx
#print axioms FieldTarget.AreaReview.Scale.paired_transfer
#print axioms FieldTarget.AreaReview.Scale.field_iff_paired
