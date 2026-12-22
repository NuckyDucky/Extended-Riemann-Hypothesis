import GreenMixMenu
import GreenMixSupply
import GreenMixCubic

/-! The bad zeros can even be different in every field. For any requested
width a successful family must contain a member respecting that zero bound. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower GreenFieldEnergy Filter Real
open GreenFixedCharge GreenTowerMask Finset
open scoped Topology

variable {K : Type*} [Field K] [NumberField K] (S : Finset (Over K))

def Clear (E : Over K) (D : ℝ) : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta E.M Z → ∀ w : ℂ, w.re < 1 → Z w = 0 →
    w.re ≤ 1/2 + (1/2)/(1+D/2)

theorem separate (hne : S.Nonempty) {D : ℝ} (hd : 0 < D)
    (bad : ∀ E ∈ S, ¬ Clear E D) :
    ∀ᶠ a : ℝ in atTop, ∃ T, Full a ((1+D/2)*a) T ∧
      ∀ E ∈ S, 2*exp (1/2*a) < total E a ((1+D/2)*a) T := by
  let R := 1+D/2
  have hr : 1 < R := by unfold R; linarith
  let ε := 1 / (2*(S.card:ℝ))
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1 := by
    have h : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    exact (div_lt_iff₀ (by positivity : 0 < 2*(S.card:ℝ))).mpr (by linarith)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ E ∈ S, ∀ᶠ a : ℝ in atTop, ∀ l : Over K → ℝ,
      (∀ j ∈ S, 0 ≤ l j) → (∑ j ∈ S, l j) = 1 → ε ≤ l E →
      exp ((1/2+t)*a) < pos (fun i => ∑ j ∈ S, l j * centeredSplitPrimeCellScore j.M i)
        a ((R-t)*a) := by
    refine (eventually_all_finset S).mpr fun E hE => ?_
    have h := bad E hE
    unfold Clear at h
    push Not at h
    obtain ⟨Z,hZ,w,h1,hz,hw⟩ := h
    have hr0 : 0 < R := by linarith
    have ha : 1/2 < w.re := by
      have hh : 0 < (1/2)/R := by positivity
      unfold R at hh
      linarith
    have hk : 1/2 < R*(w.re-1/2) := by
      rw [mul_comm]
      apply (div_lt_iff₀ hr0).mp
      unfold R; linarith
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 1/2+t < (R-t)*(w.re-1/2) := by
      have hcont : Continuous (fun t : ℝ => (R-t)*(w.re-1/2)-(1/2+t)) := by fun_prop
      have hpos : 0 < (R-0)*(w.re-1/2)-(1/2+0) := by linarith
      exact ((hcont.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono
        nhdsWithin_le_nhds).mono fun t h => sub_pos.mp h
    filter_upwards [hp,self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show 0 < R-1 by linarith))] with t hp ht hu
    have ht' : 0 < t := ht
    exact anchor S hE hZ ha h1 hz he he' (by linarith) (by linarith) hp
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < R-1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (gt_mem_nhds (show 0 < R-1 by linarith))] with t h1 h2 using ⟨h1,h2⟩
  obtain ⟨t,hwin,ht0,ht'⟩ := (ht.and hsmall).exists
  refine Filter.Eventually.mono (subset S hne (by norm_num : (0:ℝ)<1/2) hr
    ⟨1/2+t,R-t,by linarith,by linarith,by linarith,?_⟩) (fun a hh => ?_)
  case refine_2 =>
    obtain ⟨T,hT,hf,he⟩ := hh
    exact ⟨T,⟨hT,hf⟩,he⟩
  filter_upwards [(eventually_all_finset S).mpr hwin] with a ha
  intro l hl hs
  obtain ⟨E,hE,hε⟩ : ∃ E ∈ S, ε ≤ l E := by
    by_contra! hn
    have hh := sum_le_sum (fun E hE => (hn E hE).le)
    rw [hs,sum_const,nsmul_eq_mul] at hh
    have eq : (S.card:ℝ) * ε = 1/2 := by unfold ε; field_simp
    linarith
  exact ha E hE l hl hs hε

theorem width_member (hne : S.Nonempty) {D : ℝ} (hd : 0 < D)
    (p : ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, History S δ u) : ∃ E ∈ S, Clear E D := by
  by_contra! h
  obtain ⟨t,ht⟩ := eventually_atTop.mp (separate S hne hd h)
  obtain ⟨u,hu,δ,hδ,hist⟩ := p (max t (max 2 ((2+D)/D)))
  have hu2 : 2 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hud : (2+D)/D ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  obtain ⟨T,hT,hE⟩ := ht (u+1) (by linarith [(le_max_left _ _).trans hu])
  obtain ⟨hf,heq⟩ := hT.widen (K := K)
    (by unfold stop; nlinarith : (1+D/2)*(u+1) ≤ stop δ u)
  obtain ⟨E,he,κ,_,hκ,G,hg,hb⟩ := hist T hf
  have hd' := hd.trans_le hδ
  have ht' : (2+δ)/δ ≤ u := by
    rw [div_le_iff₀ hd']
    nlinarith only [(div_le_iff₀ hd).mp hud,
      mul_nonneg (sub_nonneg.mpr hδ) (show 0 ≤ u-1 by linarith)]
  have hcost : total E (u+1) (stop δ u) T - adaptive E.M δ u T G ≤ exp (κ*u)/8 :=
    adaptive_cost E.M hκ hd' hu2 ht' hf.1 hg
  rw [heq E] at hcost
  have hx := exp_le_exp.mpr (show κ*u ≤ u/2 by nlinarith)
  have hx' := exp_le_exp.mpr (show u/2 ≤ 1/2*(u+1) by linarith)
  linarith only [hcost,hb,hx,hx',hE E he,exp_pos (u/2)]

theorem fixed_histories (hne : S.Nonempty) :
    Wide (History S) ↔ ∃ E ∈ S, DedekindZetaRH E.M := by
  constructor
  · intro p
    by_contra! h
    have ev : ∀ᶠ D : ℝ in atTop, ∀ E ∈ S, ¬ Clear E D := by
      refine (eventually_all_finset S).mpr fun E he => ?_
      obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right (h E he)
      have ha : 0 < w.re-1/2 := by linarith
      filter_upwards [eventually_ge_atTop (1/(w.re-1/2))] with D hd
      have hd' : 0 < D := (div_pos one_pos ha).trans_le hd
      intro hc
      have hx := hc Z hZ w h1 hz
      have hlt : 1/2 < (w.re-1/2)*(1+D/2) := by
        nlinarith [(div_le_iff₀ ha).mp hd]
      linarith only [hx,(div_lt_iff₀ (show 0 < 1+D/2 by positivity)).mpr hlt]
    obtain ⟨D,hD,hd⟩ := (ev.and (eventually_gt_atTop (0:ℝ))).exists
    obtain ⟨E,he,hh⟩ := width_member S hne hd (p D hd)
    exact hD E he hh
  · intro p D hd t
    obtain ⟨u,hu,δ,hδ,hm⟩ := (fixed_family S hne).mpr p D hd (max t 2)
    exact ⟨u,(le_max_left _ _).trans hu,δ,hδ,
      with_history ((le_max_right _ _).trans hu) (select hne hm)⟩

#print axioms separate
#print axioms width_member
#print axioms fixed_histories
end GreenMix
