import GreenMixBasic

/-! Regularization of removed poles and the limit of a normalized
Laplace coefficient at a disc with one possible boundary pole. -/
noncomputable section
namespace GreenMix
open Complex Filter Set Deduction
open scoped Topology

def Part (Φ : ℂ → ℂ) (p c : ℂ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ∀ᶠ s in 𝓝[≠] p, Φ s = c / (s-p) + H s

def patch (Φ : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[≠] z) Φ

theorem ordinary {Φ : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ Φ p) : Part Φ p 0 :=
  ⟨Φ,h,by simp⟩

theorem Part.mult {Φ A : ℂ → ℂ} {p c : ℂ} (h : Part Φ p c) (ha : AnalyticAt ℂ A p) :
    Part (fun s => A s * Φ s) p (A p * c) := by
  obtain ⟨H,hH,he⟩ := h
  have hD : AnalyticAt ℂ (dslope A p) p := by
    obtain ⟨_,hp⟩ := ha
    exact ⟨_,hp.dslope_fslope⟩
  refine ⟨fun s => dslope A p s * c + A s * H s,
    (hD.mul analyticAt_const).add (ha.mul hH),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with s hs hn
  have hn' : s ≠ p := hn
  rw [hs,dslope_of_ne _ hn',slope_def_field]
  ring

theorem patch_eq {Φ : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ Φ p) :
    patch Φ =ᶠ[𝓝 p] Φ := by
  filter_upwards [h.eventually_analyticAt] with z hz
  exact (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem Part.fill {Φ : ℂ → ℂ} {p : ℂ} (h : Part Φ p 0) : AnalyticAt ℂ (patch Φ) p := by
  obtain ⟨H,hH,he⟩ := h
  simp only [zero_div,zero_add] at he
  have ht : Tendsto Φ (𝓝[≠] p) (𝓝 (H p)) :=
    (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm he)
  refine hH.congr ?_
  have hnear : ∀ᶠ s in 𝓝 p, s ≠ p → Φ s = H s := eventually_nhdsWithin_iff.mp he
  filter_upwards [hH.eventually_analyticAt,hnear.eventually_nhds] with z hz hn
  by_cases heq : z = p
  · subst z
    exact ht.limUnder_eq.symm
  · have hh : H =ᶠ[𝓝 z] Φ := by
      filter_upwards [hn,isOpen_ne.mem_nhds heq] with w hw hw' using (hw hw').symm
    exact ((hz.continuousAt.tendsto.congr' hh).mono_left nhdsWithin_le_nhds).limUnder_eq.symm

theorem Part.patched {Φ : ℂ → ℂ} {p c : ℂ} (h : Part Φ p c) :
    Part (patch Φ) p c := by
  obtain ⟨H,hH,he⟩ := h
  refine ⟨H,hH,?_⟩
  have hnear : ∀ᶠ s in 𝓝 p, s ≠ p → Φ s = c/(s-p) + H s :=
    eventually_nhdsWithin_iff.mp he
  filter_upwards [nhdsWithin_le_nhds hH.eventually_analyticAt,
    nhdsWithin_le_nhds hnear.eventually_nhds,self_mem_nhdsWithin] with z hz hn hne
  have heq : z ≠ p := hne
  have hh : (fun w => c/(w-p) + H w) =ᶠ[𝓝 z] Φ := by
    filter_upwards [hn,isOpen_ne.mem_nhds heq] with w hw hw' using (hw hw').symm
  have ha : ContinuousAt (fun w => c/(w-p) + H w) z :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr heq)).add hz.continuousAt
  exact ((ha.tendsto.congr' hh).mono_left nhdsWithin_le_nhds).limUnder_eq

theorem regular {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    {z : ℂ} (hz : 0 < z.re) (hn : z ∉ Z) : AnalyticAt ℂ Φ z := by
  have ho : {s : ℂ | 0 < s.re} \ Z ∈ 𝓝 z := by
    have he := eventually_nhdsWithin_iff.mp (hp.iso z hz)
    have ho' : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [he,ho'.mem_nhds hz]
      with w hw hw'
    exact ⟨hw',fun hh => hw (show w ≠ z from fun e => hn (e ▸ hh)) hh⟩
  exact hp.diff.analyticAt ho

theorem regular_center {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    {z : ℂ} (hz : 2 < z.re) : AnalyticAt ℂ Φ z :=
  regular hp (by linarith) fun hh => hz.not_ge (landau_pole_re_le hp z hh)

#print axioms Part.fill
#print axioms Part.patched
#print axioms regular
end GreenMix
