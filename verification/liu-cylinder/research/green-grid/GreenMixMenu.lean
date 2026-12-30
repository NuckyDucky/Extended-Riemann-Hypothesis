import GreenMixAnchor

/-! What can a *fixed* finite list accomplish at arbitrarily large widths?
A successful changing mixture forces RH for at least one list member.
A fixed probability vector forces RH for its entire positive support. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower Filter GreenFieldEnergy
open GreenFixedCharge GreenWaveCell Finset Real
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (S : Finset (Over K))

def Wide (P : ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ t : ℝ, ∃ u ≥ t, ∃ δ ≥ D, P δ u

def Vector (l : Over K → ℝ) (δ u : ℝ) : Prop :=
  pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
    (u+1) (stop δ u) ≤ exp (u/2)

theorem carried {E : Over K} (hE : E ∈ S) {ε : ℝ} (he : 0 < ε)
    (p : Wide (Carries S E ε)) : DedekindZetaRH E.M := by
  by_contra bad
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := GreenTower.right bad
  have ha : 0 < w.re-1/2 := by linarith
  let D := 1/(w.re-1/2)
  have hd : 0 < D := div_pos one_pos ha
  have hb := member_bound S hE hd he (p D hd) hZ h1 hz
  have hh : 1/2 < (w.re-1/2)*(1+D/2) := by
    have hx : D*(w.re-1/2) = 1 := div_mul_cancel₀ _ ha.ne'
    nlinarith
  have hm := (div_lt_iff₀ (show 0 < 1+D/2 by positivity)).mpr hh
  linarith

theorem vector_iff (l : Over K → ℝ) (hl : ∀ E ∈ S, 0 ≤ l E) (hs : ∑ E ∈ S, l E = 1) :
    Wide (Vector S l) ↔ ∀ E ∈ S, 0 < l E → DedekindZetaRH E.M := by
  constructor
  · intro p E he hp
    refine carried S he hp (fun D hd t => ?_)
    obtain ⟨u,hu,δ,hδ,hb⟩ := p D hd t
    exact ⟨u,hu,δ,hδ,l,hl,hs,le_rfl,hb⟩
  · intro p D hd t
    have hev : ∀ᶠ a : ℝ in atTop, ∀ E ∈ S, 0 < l E →
        pos (centeredSplitPrimeCellScore E.M) a ((1+D/2)*a) ≤ exp (1/4*a) := by
      refine (eventually_all_finset S).mpr fun E he => ?_
      by_cases hp : 0 < l E
      · filter_upwards [(GreenFieldWindows.late_iff E.M).mpr (p E he hp)
          (1/4) (D/2) (by norm_num) (half_pos hd)] with a ha
        exact fun _ => (GreenFieldPulse.test _ _ _ (exp_pos _)).mpr ha
      · exact Eventually.of_forall fun _ h => (hp h).elim
    obtain ⟨r,hr⟩ := eventually_atTop.mp hev
    let u := max t (max r 1)
    have hu : 1 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
    have hr' : r ≤ u := (le_max_left _ _).trans (le_max_right _ _)
    let a := u+1
    let b := stop D u
    let x := fun E : Over K => centeredSplitPrimeCellScore E.M
    refine ⟨u,le_max_left _ _,D,le_rfl,?_⟩
    have hsum : pos (fun i => ∑ E ∈ S, l E * x E i) a b ≤
        ∑ E ∈ S, l E * pos (x E) a b := by
      simp only [pos,cell_price,mul_sum]
      rw [sum_comm (s := S)]
      refine sum_le_sum fun i _ => max_le (sum_le_sum fun E he => ?_) ?_
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hl E he)
      · exact sum_nonneg fun E he => mul_nonneg (hl E he) (le_max_right _ _)
    refine hsum.trans ?_
    have hb : exp (u/2) = ∑ E ∈ S, l E * exp (u/2) := by rw [← sum_mul,hs,one_mul]
    rw [hb]
    refine sum_le_sum fun E he => ?_
    rcases (hl E he).eq_or_lt with h|h
    · simp [← h]
    · have hx := hr (u+1) (by linarith) E he h
      exact mul_le_mul_of_nonneg_left (hx.trans (exp_le_exp.mpr (by linarith))) h.le

theorem frequent_member (hne : S.Nonempty) (p : Wide (Mixed S)) :
    ∃ E ∈ S, Wide (Carries S E (1/(S.card:ℝ))) := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  by_contra hn
  have hnone (E) (he : E ∈ S) : ¬ Wide (Carries S E (1/(S.card:ℝ))) :=
    fun h => hn ⟨E,he,h⟩
  have ev : ∀ᶠ r : ℝ in atTop, ∀ E ∈ S, ∀ u ≥ r, ∀ δ ≥ r,
      ¬ Carries S E (1/(S.card:ℝ)) δ u := by
    refine (eventually_all_finset S).mpr fun E he => ?_
    have h := hnone E he
    unfold Wide at h
    push Not at h
    obtain ⟨D,_,t,ht⟩ := h
    filter_upwards [eventually_ge_atTop D,eventually_ge_atTop t] with r hd hr
    exact fun u hu δ hδ => ht u (hr.trans hu) δ (hd.trans hδ)
  obtain ⟨r,hr⟩ := eventually_atTop.mp ev
  let D := max r 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨u,hu,δ,hδ,l,hl,hs,hb⟩ := p D hd D
  have lt (E) (he : E ∈ S) : l E < 1/(S.card:ℝ) :=
    lt_of_not_ge fun h => hr D (le_max_left _ _) E he u hu δ hδ ⟨l,hl,hs,h,hb⟩
  have h := sum_lt_sum (fun E he => (lt E he).le)
    (hne.imp fun E he => ⟨he,lt E he⟩)
  rw [hs,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne'] at h
  exact h.false

theorem fixed_family (hne : S.Nonempty) :
    Wide (Mixed S) ↔ ∃ E ∈ S, DedekindZetaRH E.M := by
  constructor
  · intro h
    obtain ⟨E,he,hp⟩ := frequent_member S hne h
    exact ⟨E,he,carried S he (div_pos one_pos (Nat.cast_pos.mpr (card_pos.mpr hne))) hp⟩
  · rintro ⟨E,he,hE⟩
    let l := fun j => if j = E then (1:ℝ) else 0
    have hl : ∀ j ∈ S, 0 ≤ l j := by intro j _; unfold l; split <;> norm_num
    have hs : ∑ j ∈ S, l j = 1 := by simp [l,he]
    have h := (vector_iff S l hl hs).mpr (by
      intro j _ hj
      by_cases e : j = E
      · rwa [e]
      · simp [l,e] at hj)
    intro D hd t
    obtain ⟨u,hu,δ,hδ,hb⟩ := h D hd t
    exact ⟨u,hu,δ,hδ,l,hl,hs,hb⟩

#print axioms carried
#print axioms vector_iff
#print axioms frequent_member
#print axioms fixed_family
end GreenMix
