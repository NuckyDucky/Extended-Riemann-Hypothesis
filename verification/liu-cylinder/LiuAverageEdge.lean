import LiuAverageRectangle

/-! The continuation used in the Gaussian rectangle specifies equality
only on the right edge. Vanishing there determines the whole interior.
At the edge we can extend by zero because the vertical derivative is zero. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Complex

theorem vertical_unique {z : ℂ} {a H : ℝ} (he : z.re = a)
    (hi : z.im ∈ Set.Ioo (-H) H) :
    UniqueDiffWithinAt ℂ {w : ℂ | w.re = a ∧ w.im ∈ Set.Icc (-H) H} z := by
  rw [uniqueDiffWithinAt_iff_accPt,accPt_iff_frequently]
  have hv : Tendsto (point a) (𝓝[≠] z.im) (𝓝 z) := by
    have h : Continuous (point a) := by unfold point; fun_prop
    have hp : point a z.im = z := by rw [point,← he,Complex.re_add_im]
    simpa only [hp] using (h.continuousAt (x:=z.im)).continuousWithinAt (s:={z.im}ᶜ) |>.tendsto
  apply hv.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hi)]
    with t ht ht'
  have hp : (point a t).im = t := by simp [point]
  exact ⟨fun hh => ht (hp.symm.trans (congrArg Complex.im hh)),
    by simp [point],by rw [hp]; exact Set.Ioo_subset_Icc_self ht'⟩

theorem rect_acc {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H)
    {z : ℂ} (hz : z ∈ rectangle r a H) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ interior (rectangle r a H) := by
  by_cases h : z ∈ interior (rectangle r a H)
  · apply Eventually.frequently
    exact mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds h)
  have hc : z ∈ closure (interior (rectangle r a H)) := by
    rw [rectangle,Complex.interior_reProdIm,interior_Icc,interior_Icc,Complex.closure_reProdIm,
      closure_Ioo (by linarith : -r ≠ a),closure_Ioo (by linarith : -H ≠ H)]
    exact hz
  rw [← accPt_iff_frequently_nhdsNE,accPt_iff_frequently]
  exact (mem_closure_iff_frequently.mp hc).mono fun w hw => ⟨fun e => h (e ▸ hw),hw⟩

theorem right_edge_zero {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (rectangle r a H))
    (he : ∀ t ∈ Set.Icc (-H) H, f (point a t) = 0) :
    Set.EqOn f 0 (interior (rectangle r a H)) := by
  let S := rectangle r a H
  let V := {w : ℂ | w.re = a ∧ w.im ∈ Set.Icc (-H) H}
  let U := Complex.reProdIm (Set.Ioo (-r) (a+1)) (Set.Ioo (-H) H)
  let g (z : ℂ) := if z.re ≤ a then f z else 0
  have hVS : V ⊆ S := fun z hz => ⟨⟨by linarith [hz.1],hz.1.le⟩,hz.2⟩
  have hV (z : ℂ) (hz : z ∈ V) : f z = 0 := by
    simpa only [point,← hz.1,Complex.re_add_im] using he z.im hz.2
  have hg (z : ℂ) (hz : z ∈ S) : g z = f z := ite_eq_left hz.1.2
  have ho : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hc : Convex ℝ U :=
    ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hd : DifferentiableOn ℂ g U := by
    intro z hz
    have hu : U ∈ 𝓝 z := ho.mem_nhds hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy z.re a with hl|hm|hr'
    · have hs : S ∈ 𝓝 z := by
        filter_upwards [hu,(isOpen_lt continuous_re continuous_const).mem_nhds hl] with w hw hw'
        exact ⟨⟨hw.1.1.le,le_of_lt hw'⟩,Set.Ioo_subset_Icc_self hw.2⟩
      exact (hf.differentiableAt hs).congr_of_eventuallyEq
        (Eventually.mono hs (fun w hw => hg w hw))
    · have hv : z ∈ V := ⟨hm,Set.Ioo_subset_Icc_self hz.2⟩
      have hz' := hVS hv
      have hf' := (hf z hz').hasDerivWithinAt
      have h0 : HasDerivWithinAt f 0 V z :=
        (hasDerivWithinAt_const z V (0:ℂ)).congr hV (hV z hv)
      have hder := UniqueDiffWithinAt.eq_deriv V (vertical_unique hm hz.2)
        (hf'.mono hVS) h0
      rw [hder] at hf'
      have hleft : HasDerivWithinAt g 0 S z := hf'.congr hg (hg z hz')
      have hright : HasDerivWithinAt g 0 {w : ℂ | a < w.re} z :=
        (hasDerivWithinAt_const z {w : ℂ | a < w.re} (0:ℂ)).congr
          (fun _ h => ite_eq_right (not_le.mpr h)) ((hg z hz').trans (hV z hv))
      refine ((hleft.union hright).hasDerivAt ?_).differentiableAt
      filter_upwards [hu] with w hw
      rcases le_or_gt w.re a with hw'|hw'
      · exact Or.inl ⟨⟨hw.1.1.le,hw'⟩,Set.Ioo_subset_Icc_self hw.2⟩
      · exact Or.inr hw'
    · apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hr'] with w hw
      exact ite_eq_right (not_le.mpr hw)
  let z₀ := point (a+1/2) 0
  have hz₀ : z₀ ∈ U := by
    simp [U,z₀,point,Complex.mem_reProdIm]
    constructor <;> first | constructor <;> linarith | linarith
  have hz : g =ᶠ[𝓝 z₀] 0 := by
    have hl : a < z₀.re := by simp [z₀,point]
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hl] with w hw
    exact ite_eq_right (not_le.mpr hw)
  have hall := (hd.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected hz₀ hz
  intro z hz'
  have hs : z ∈ S := interior_subset hz'
  rw [rectangle,Complex.interior_reProdIm,interior_Icc,interior_Icc] at hz'
  exact (hg z hs).symm.trans (hall (show z ∈ U from
    ⟨⟨hz'.1.1,lt_trans hz'.1.2 (by linarith)⟩,hz'.2⟩))

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.right_edge_zero
#print axioms FieldTarget.LiuAverage.rect_acc
