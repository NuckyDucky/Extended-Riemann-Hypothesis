import LiuFieldArea
import DedekindFiniteStripCounts

/-! A single joint small-value estimate on arbitrarily large boxes.
Use the actual mixed-theta Mellin term and its field constant.
The dyadic level can be chosen after the box. -/

noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Set MeasureTheory Filter Topology ArtinPrimitiveRootsConjecture
open StripCover

def level (k : ℕ) : ℝ := (1/2 : ℝ)^k

def budget (n : ℕ) (t : ℝ) : ℝ := 1 / ((n : ℝ) + 1) * t^2

theorem level_pos (k : ℕ) : 0 < level k := by unfold level; positivity

theorem level_le (k : ℕ) : level k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem budget_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < budget n t := by
  unfold budget
  positivity

/-- Every fixed compact test region fits in all sufficiently large boxes. -/
theorem captures {B : Set ℂ} (hc : IsCompact B) (hi : B ⊆ right) :
    ∃ N : ℕ, ∀ n ≥ N, B ⊆ rightBox n := by
  obtain ⟨a,ha,hl⟩ := hc.exists_forall_le' (f := fun z => z.re - 1/2)
    (continuous_re.sub continuous_const).continuousOn
    (a := 0) (fun z hz => sub_pos.mpr (hi hz).1)
  obtain ⟨b,hb,hu⟩ := hc.exists_forall_le' (f := fun z => 1 - z.re)
    (continuous_const.sub continuous_re).continuousOn
    (a := 0) (fun z hz => sub_pos.mpr (hi hz).2)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn continuous_im.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1 / min a b) M)
  refine ⟨N, ?_⟩
  intro n hn z hz
  have h : max (1 / min a b) M < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hm : margin n ≤ min a b := by
    unfold margin
    apply (one_div_le (by positivity : 0 < (n : ℝ) + 5) (lt_min ha hb)).2
    linarith [(le_max_left _ _).trans h.le]
  have him := (hM z hz).trans ((le_max_right _ _).trans h.le)
  rw [Real.norm_eq_abs] at him
  exact Complex.mem_reProdIm.mpr
    ⟨⟨by linarith [hm.trans (min_le_left a b),hl z hz],
      by linarith [hm.trans (min_le_right a b),hu z hz]⟩, abs_le.mp him⟩

/-- No calibration to the derivative. Even the levels need not be ordered. -/
theorem thin_of_one_scale {F : ℂ → ℂ}
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      volume (low F (rightBox n) t) < ENNReal.ofReal (budget n t)) : Thin F := by
  intro B hc hi η r hη hr
  obtain ⟨N,hN⟩ := captures hc hi
  let d := min 1 (r/2)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hs : 0 < η*d^2 := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / (η*d^2))
  obtain ⟨n,hn,t,ht,ht1,harea⟩ := h (max N M)
  have hb := hN n ((le_max_left _ _).trans hn)
  have hMN : (M:ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
  have hbudget : 1 / ((n : ℝ)+1) ≤ η*d^2 := by
    apply (one_div_le (by positivity) hs).2
    linarith
  have hsub : low F B (d*t) ⊆ low F (rightBox n) t :=
    fun z hz => ⟨hb hz.1,hz.2.trans_le (mul_le_of_le_one_left ht.le (min_le_left _ _))⟩
  refine ⟨d*t, mul_pos hd ht, ?_, (measure_mono hsub).trans_lt (harea.trans_le ?_)⟩
  · have hdt := mul_le_of_le_one_right hd.le ht1
    linarith [show d ≤ r/2 from min_le_right _ _]
  · apply ENNReal.ofReal_le_ofReal
    unfold budget
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)

def hits (F : ℂ → ℂ) (B : Set ℂ) (t : ℝ) : Set ℂ :=
  {z ∈ B | |(F z).re| < t ∧ |(F z).im| < t}

theorem low_subset_hits {F : ℂ → ℂ} {B : Set ℂ} {t : ℝ} :
    low F B t ⊆ hits F B t := fun _ hz =>
  ⟨hz.1, (abs_re_le_norm _).trans_lt hz.2, (abs_im_le_norm _).trans_lt hz.2⟩

/-- One chosen dyadic threshold for a simultaneous hit in the two signed coordinates. -/
def Sparse (F : ℂ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
    volume (hits F (rightBox n) (level k)) < ENNReal.ofReal (budget n (level k))

theorem sparse_iff {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F right) :
    Sparse F ↔ Thin F := by
  constructor
  · intro h
    apply thin_of_one_scale
    intro N
    obtain ⟨n,hn,k,hk⟩ := h N
    exact ⟨n,hn,level k,level_pos k,level_le k,(measure_mono low_subset_hits).trans_lt hk⟩
  · intro h N
    have hc : IsCompact (rightBox N) := isCompact_Icc.reProdIm isCompact_Icc
    have hi : rightBox N ⊆ right := fun _ hz => rightBox_subset hz
    have hne := (thin_iff hf).mp h
    obtain ⟨a, ha, hbound⟩ := hc.exists_forall_le' (hf.continuousOn.mono hi).norm
      (a := 0) (fun z hz => norm_pos_iff.mpr (hne z (hi hz)))
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < a/2 by positivity)
      (show (1/2 : ℝ) < 1 by norm_num)
    change level k < a/2 at hk
    have he : hits F (rightBox N) (level k) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      linarith [hbound z hz.1, norm_le_abs_re_add_abs_im (F z), hz.2.1, hz.2.2]
    refine ⟨N, le_rfl, k, ?_⟩
    rw [he, measure_empty]
    exact ENNReal.ofReal_pos.mpr (budget_pos _ (level_pos _))

/-- Use the project's entire mixed-theta reading, already used to count zeros. -/
theorem field_iff_sparse (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ Sparse (mixedThetaEntireReading K) := by
  rw [sparse_iff (mixedThetaEntireReading_differentiable K).differentiableOn,
    thin_iff (mixedThetaEntireReading_differentiable K).differentiableOn, field_iff,
    thin_iff ((mixedThetaSignedReading_differentiableOn K).mono
      (fun z (hz : z ∈ right) => show 0 < z.re ∧ z.re < 1 from
        ⟨(by norm_num : (0:ℝ) < 1/2).trans hz.1, hz.2⟩))]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [mixedThetaEntireReading_eq_signed K z ((by norm_num : (0:ℝ) < 1/2).trans hz.1) hz.2]

end FieldTarget.AreaReview.Scale
end
#print axioms FieldTarget.AreaReview.Scale.thin_of_one_scale
#print axioms FieldTarget.AreaReview.Scale.field_iff_sparse
