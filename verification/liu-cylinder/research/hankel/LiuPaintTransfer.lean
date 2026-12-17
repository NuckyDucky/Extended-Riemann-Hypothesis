import LiuPaintMotion

/-! Nick's original Dottie atlas transports an input between two readings by
preserving its value. Here the source and destination need only be analytic
near their respective points. The contraction is uniform for pairs of inputs
in one neighborhood. We apply it to two readings of the same field sum. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion
open Complex Filter Topology MeasureTheory StripCover AreaReview.Scale
open scoped NNReal

/-- Local value transport between possibly different input and output centres.
The destination must be regular. -/
def Contracts (H G : ℂ → ℂ) (x y : ℂ) : Prop :=
  deriv G y ≠ 0 ∧ ∃ T : ℂ → ℂ, AnalyticAt ℂ T x ∧ T x = y ∧
    (∀ᶠ z in 𝓝 x, G (T z) = H z) ∧
    ∃ k : ℝ≥0, k < 1 ∧ ∃ U ∈ 𝓝 x, LipschitzOnWith k T U

theorem transport_ratio {H G T : ℂ → ℂ} {x y : ℂ}
    (hg : AnalyticAt ℂ G y)
    (hne : deriv G y ≠ 0) (ht : AnalyticAt ℂ T x) (hy : T x = y)
    (he : ∀ᶠ z in 𝓝 x, G (T z) = H z) :
    deriv T x = deriv H x / deriv G y := by
  subst y
  have he' : H =ᶠ[𝓝 x] G ∘ T := EventuallyEq.symm he
  have hd := (hg.differentiableAt.hasDerivAt.comp x
    ht.differentiableAt.hasDerivAt).congr_of_eventuallyEq he'
  rw [hd.deriv, mul_div_cancel_left₀ _ hne]

theorem transport_exists {H G : ℂ → ℂ} {x y : ℂ}
    (hh : AnalyticAt ℂ H x) (hg : AnalyticAt ℂ G y) (he : H x = G y)
    (hne : deriv G y ≠ 0) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T x ∧ T x = y ∧ ∀ᶠ z in 𝓝 x, G (T z) = H z := by
  let R := hg.hasStrictDerivAt.localInverse G (deriv G y) y hne
  have hr : AnalyticAt ℂ R (H x) := by rw [he]; exact hg.analyticAt_localInverse hne
  let T := R ∘ H
  have ht : AnalyticAt ℂ T x := hr.comp hh
  have hy : T x = y := by
    change R (H x) = y
    rw [he]
    exact (hg.hasStrictDerivAt.eventually_left_inverse hne).self_of_nhds
  have heq : ∀ᶠ z in 𝓝 x, G (T z) = H z := by
    have hlim : Tendsto H (𝓝 x) (𝓝 (G y)) := he ▸ hh.continuousAt.tendsto
    exact hlim.eventually (hg.hasStrictDerivAt.eventually_right_inverse hne)
  exact ⟨T,ht,hy,heq⟩

theorem atlas_iff {H G : ℂ → ℂ} {x y : ℂ}
    (hh : AnalyticAt ℂ H x) (hg : AnalyticAt ℂ G y) (he : H x = G y) :
    Contracts H G x y ↔ ‖deriv H x‖ < ‖deriv G y‖ := by
  constructor
  · rintro ⟨hne,T,ht,hy,heq,k,hk,U,hU,hL⟩
    have hv : ‖deriv T x‖ < 1 :=
      (norm_deriv_le_of_lipschitzOn hU hL).trans_lt (by exact_mod_cast hk)
    rwa [transport_ratio hg hne ht hy heq,norm_div, div_lt_one (norm_pos_iff.mpr hne)] at hv
  · intro h
    have hpos := lt_of_le_of_lt (norm_nonneg _) h
    have hne := norm_pos_iff.mp hpos
    obtain ⟨T,ht,hy,heq⟩ := transport_exists hh hg he hne
    have hder : ‖deriv T x‖ < 1 := by
      rw [transport_ratio hg hne ht hy heq,norm_div, div_lt_one hpos]
      exact h
    obtain ⟨k,hk,hk'⟩ := exists_between (show ‖deriv T x‖₊ < 1 by exact_mod_cast hder)
    refine ⟨hne,T,ht,hy,heq,k,hk',?_⟩
    exact ht.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt k
      (by simpa using hk)

/-- The anchor w changes with the test point. -/
def tilt (P : ℂ → ℂ) (w : ℂ) (C : ℝ) (z : ℂ) : ℂ :=
  exp (2 * (C:ℂ) * (z-w)) * P z

theorem tilt_deriv {P : ℂ → ℂ} {w : ℂ} (hp : AnalyticAt ℂ P w) (C : ℝ) :
    deriv (tilt P w C) w = deriv P w + 2 * (C:ℂ) * P w := by
  have hd := (((hasDerivAt_id' w).sub_const w).const_mul (2*(C:ℂ))).cexp.fun_mul
    hp.differentiableAt.hasDerivAt
  unfold tilt
  simpa [add_comm] using hd.deriv

theorem contraction_iff {P : ℂ → ℂ} {w : ℂ} (hp : AnalyticAt ℂ P w) (C : ℝ) :
    Contracts (tilt P w C) P w w ↔ marginAlong C (P w) (deriv P w) < 0 := by
  have ht : AnalyticAt ℂ (tilt P w C) w := by
    unfold tilt
    exact AnalyticAt.mul (by fun_prop) hp
  rw [atlas_iff ht hp (by simp [tilt]), tilt_deriv hp, marginAlong, sub_neg]

/-- Every analytic paint with the same value and tangent at the anchor
selects exactly the same centers, even when later movements differ. -/
theorem same_first_order {P W : ℂ → ℂ} {w : ℂ} {C : ℝ}
    (hp : AnalyticAt ℂ P w) (hw : AnalyticAt ℂ W w) (hw0 : W w = 1)
    (hw1 : deriv W w = 2 * (C:ℂ)) :
    Contracts (W * P) P w w ↔ Contracts (tilt P w C) P w w := by
  rw [atlas_iff (hw.mul hp) hp (by simp [hw0]), contraction_iff hp, marginAlong, sub_neg,
    deriv_mul hw.differentiableAt hp.differentiableAt, hw1, hw0, one_mul, add_comm]

variable (K : Type) [Field K] [NumberField K]

theorem left_contracts {s : ℂ} {m : ℕ} (hs : s ∈ AreaReview.right) (hm : 0 < m)
    (ho : analyticOrderAt (mixedThetaEntireReading K) s = m) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ j : ℕ in atTop,
      Contracts (tilt (paired K j) (s-t) C) (paired K j) (s-t) (s-t) := by
  filter_upwards [left_shorter K hs hm ho hc] with t ht
  filter_upwards [ht] with j hj
  exact (contraction_iff ((paired_diff K j).analyticAt _) _).mpr hj

def contractingCenters (n : ℕ) (C : ℝ) (j : ℕ) : Set ℂ :=
  {w ∈ rightBox n | Contracts (tilt (paired K j) w C) (paired K j) w w}

theorem same_centers (n : ℕ) (C : ℝ) (j : ℕ) :
    shorter K n C j = contractingCenters K n C j := by
  ext w
  simp only [shorter, contractingCenters, Set.mem_ofPred_eq,
    contraction_iff ((paired_diff K j).analyticAt w), marginAlong, sub_neg]

theorem statement_iff_contracting :
    _root_.ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
        ∃ᶠ j : ℕ in atTop, volume (contractingCenters L n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
  rw [statement_iff_shorter]
  simp only [same_centers]

end FieldTarget.PaintBlock.Motion
end
#print axioms FieldTarget.PaintBlock.Motion.atlas_iff
#print axioms FieldTarget.PaintBlock.Motion.statement_iff_contracting
