import BaireWidths
import CutoffSchedule
import SharpSameWindow
import VaryingSelection

namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter Real CutoffSchedule
open scoped Classical Topology
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- A stable distant-pair witness at the prescribed exponent.
The same integer H is both the cutoff and the exponential budget. -/
def GoodWidth (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : Set ℝ :=
  {δ | ∃ U : ℝ, (n : ℝ) ≤ U ∧ 0 < U ∧
    farIntegral a ⌊exp (ε * U)⌋₊ U ((1+δ)*U) < (3/4) * exp (ε*U)}

theorem SharpScore.good_width (h : SharpScore (weight K L))
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ δ ∈ Set.Ioo a b, GoodWidth (weight K L) ε n ∈ 𝓝 δ := by
  have hs : 0 < ε / 2 := by positivity
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((h.square hs (by linarith)).and
    ((eventually_ge_atTop (n:ℝ)).and (eventually_ge_atTop (4 / (ε/2)))))
  obtain ⟨T,M,V,hM,hT,hsmall,hv,hparams⟩ :=
    schedule (degreeSum K L) R he ha hab hb
  obtain ⟨H,hH,hHM,hfar⟩ := varying_near_selection K L T M (start ε) V
    (fun i _ => start_nonneg he i) (fun i hi => hv i (mem_range.mp hi))
    (start_mono he) hM hT hsmall
  let U := start ε H
  obtain ⟨hRU,hU,haV,hbV⟩ := hparams H (mem_range.mp hH) hHM
  obtain ⟨hS,hn,h4⟩ := hR U hRU.le
  have huv : U < V := lt_trans (lt_mul_of_one_lt_left hU (by linarith : 1 < 1+a)) haV
  have hv2 : V ≤ (1+1)*U :=
    hbV.le.trans (mul_le_mul_of_nonneg_right (by linarith) hU.le)
  have huS := (weighted_square_mono (weight K L) hU.le huv.le hv2).trans hS
  have hfour : 4 ≤ exp (ε/2*U) := by
    linarith only [(div_le_iff₀ hs).mp h4, Real.add_one_le_exp (ε/2*U)]
  have hehalf : exp (ε/2*U) ≤ exp (ε*U)/4 := by
    rw [show ε*U = ε/2*U + ε/2*U by ring, exp_add]
    nlinarith only [mul_le_mul_of_nonneg_right hfour (exp_pos (ε/2*U)).le]
  have hex : exp (ε*U) = (H:ℝ) := exp_start he (hM.trans hHM)
  have hgood : farIntegral (weight K L) ⌊exp (ε*U)⌋₊ U V < (3/4) * exp (ε*U) := by
    rw [show ⌊exp (ε*U)⌋₊ = H by rw [hex, Nat.floor_natCast]]
    change farIntegral (weight K L) H U V ≤
      (∑ m ∈ cells U V, mass U V m * (score (weight K L) m)^2) + (H:ℝ)/4 at hfar
    linarith only [huS,hfar,hehalf,hex,exp_pos (ε*U)]
  let δ := V/U-1
  have hδ : (1+δ)*U = V := by
    dsimp [δ]
    rw [show 1+(V/U-1) = V/U by ring, div_mul_cancel₀ _ hU.ne']
  refine ⟨δ, ⟨?_,?_⟩, ?_⟩
  · unfold δ
    linarith only [(lt_div_iff₀ hU).mpr haV]
  · unfold δ
    linarith only [(div_lt_iff₀ hU).mpr hbV]
  · have hc : ContinuousAt (farIntegral (weight K L) ⌊exp (ε*U)⌋₊ U) ((1+δ)*U) := by
      rw [hδ]
      exact farIntegral_continuousAt _ _ hU.le huv
    have hc' : ContinuousAt (fun d : ℝ =>
        farIntegral (weight K L) ⌊exp (ε*U)⌋₊ U ((1+d)*U)) δ :=
      hc.comp (f := fun d : ℝ => (1+d)*U) (show ContinuousAt (fun d : ℝ => (1+d)*U) δ by fun_prop)
    have hlt := hc'.eventually (gt_mem_nhds (show
        farIntegral (weight K L) ⌊exp (ε*U)⌋₊ U ((1+δ)*U) < (3/4) * exp (ε*U) by rw [hδ]; exact hgood))
    exact Filter.mem_of_superset hlt (fun d hd => ⟨U,hn,hU,hd⟩)

/-- The fixed widths are dense in (0,1). The cutoff and the bound use
exactly the same exponent, at arbitrarily late starts. -/
theorem SharpScore.far_dense (h : SharpScore (weight K L))
    {ε l r : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hl : 0 < l) (hlr : l < r) (hr : r < 1) :
    ∃ δ ∈ Set.Ioo l r, ∀ t : ℝ, ∃ U ≥ t, 0 < U ∧
      farIntegral (weight K L) ⌊exp (ε*U)⌋₊ U ((1+δ)*U) < (3/4) * exp (ε*U) := by
  obtain ⟨δ,hd,hg⟩ := fixed_width_of_local _ (h.good_width he he') hl hlr hr
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hU',hf⟩ := hg ⌈t⌉₊
  exact ⟨U, (Nat.le_ceil t).trans hU,hU',hf⟩

theorem SharpScore.exactFar (h : SharpScore (weight K L)) :
    FarBudget (weight K L) := by
  intro ε he he'
  obtain ⟨δ,hd,hg⟩ := h.far_dense he he' (l := 1/4) (r := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨δ,lt_trans (by norm_num) hd.1,fun t => ?_⟩
  obtain ⟨U,hU,_,hf⟩ := hg t
  exact ⟨U,hU,hf.le.trans (by linarith only [exp_pos (ε*U)])⟩

end FieldTarget.PrimePairs
#print axioms FieldTarget.PrimePairs.SharpScore.good_width
#print axioms FieldTarget.PrimePairs.SharpScore.far_dense
#print axioms FieldTarget.PrimePairs.SharpScore.exactFar
