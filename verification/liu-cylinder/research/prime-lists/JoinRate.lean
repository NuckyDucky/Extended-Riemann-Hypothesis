import Mathlib

/-!
Quantifiers for the original cofinal windows. The logarithmic rates below
are hypotheses. Their analytic derivation is given in ShortWindows.md and
RelativeJoins.md for the indicated fields.
-/
noncomputable section
namespace FieldTarget.ShortWindow
open Filter Topology

abbrev Area := ℝ → ℝ → ℝ

def join (P N : Area) : Area := fun u v => min (P u v) (N u v)

def net (P N : Area) : Area := fun u v => max (P u v - N u v) 0

def Cofinal (A : Area) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    A U ((1+δ)*U) ≤ Real.exp (η*U)

def Rate (A : Area) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto
    (fun U => Real.log (1 + A U ((1+δ)*U)) / U) atTop (𝓝 ((1+δ)*α))

variable {P N : Area} {α : ℝ}

/-- A common pair of limits controls the join. Two separate limsups
would not supply this argument. -/
theorem Rate.join_of_both (hp : Rate P α) (hn : Rate N α)
    (pp : ∀ u v, u ≤ v → 0 ≤ P u v) (pn : ∀ u v, u ≤ v → 0 ≤ N u v) :
    Rate (join P N) α := by
  intro δ hd
  have hm := (hp δ hd).min (hn δ hd)
  rw [min_self] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have huv : u ≤ (1+δ)*u := by nlinarith
  have hp0 : 0 < 1 + P u ((1+δ)*u) := by linarith [pp u _ huv]
  have hn0 : 0 < 1 + N u ((1+δ)*u) := by linarith [pn u _ huv]
  dsimp only [join]
  rcases le_total (P u ((1+δ)*u)) (N u ((1+δ)*u)) with h|h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right
      (Real.log_le_log hp0 (by linarith)) hu.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right
      (Real.log_le_log hn0 (by linarith)) hu.le)]

/-- At rate zero every fixed positive width works, eventually. -/
theorem Rate.eventual_bound (hp : Rate P 0) (pp : ∀ u v, u ≤ v → 0 ≤ P u v)
    {η δ : ℝ} (he : 0 < η) (hd : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, P u ((1+δ)*u) ≤ Real.exp (η*u) := by
  have ht := hp δ hd
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he), eventually_gt_atTop (0 : ℝ)] with u h hu
  have huv : u ≤ (1+δ)*u := by nlinarith
  have hpos : 0 < 1 + P u ((1+δ)*u) := by linarith [pp u _ huv]
  have hlog : Real.log (1 + P u ((1+δ)*u)) < η*u := (div_lt_iff₀ hu).mp h
  have hx := (Real.log_lt_iff_lt_exp hpos).mp hlog
  linarith only [hx]

/-- A positive rate rules out cofinal success even when the width
is allowed to depend on the requested exponent. -/
theorem Rate.cofinal_iff (hp : Rate P α) (ha : 0 ≤ α)
    (pp : ∀ u v, u ≤ v → 0 ≤ P u v) : Cofinal P ↔ α = 0 := by
  constructor
  · intro hc
    by_contra hne
    have hα := lt_of_le_of_ne ha (Ne.symm hne)
    let η : ℝ := min (α/3) (1/4)
    have he : 0 < η := by unfold η; positivity
    have hsmall : η < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
    have heα : 2*η < α := by
      have h : η ≤ α/3 := min_le_left _ _
      linarith
    obtain ⟨δ, hd, hg⟩ := hc η he hsmall
    have hsep : 2*η < (1+δ)*α := by nlinarith
    obtain ⟨t, ht⟩ := eventually_atTop.1 ((hp δ hd).eventually (lt_mem_nhds hsep))
    obtain ⟨u, hul, hu, hub⟩ := hg (max t (1/η))
    have htu : t ≤ u := (le_max_left _ _).trans hul
    have hu1 : 1/η ≤ u := (le_max_right _ _).trans hul
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity : 0 < 1/η) hu1
    have he1 : 1 ≤ u*η := (div_le_iff₀ he).mp hu1
    have hl : 2*η*u < Real.log (1 + P u ((1+δ)*u)) := (lt_div_iff₀ hu0).mp (ht u htu)
    have hpos : 0 < 1 + P u ((1+δ)*u) := by
      have huv : u ≤ (1+δ)*u := by nlinarith
      linarith [pp u _ huv]
    have h2 : 2 ≤ Real.exp (η*u) := by linarith only [Real.add_one_le_exp (η*u), he1]
    have hx : 1 + P u ((1+δ)*u) ≤ Real.exp (2*η*u) := by
      rw [show 2*η*u = η*u + η*u by ring, Real.exp_add]
      nlinarith only [hub, h2]
    exact hl.not_ge ((Real.log_le_iff_le_exp hpos).mpr hx)
  · intro h η he _
    subst α
    refine ⟨1, by norm_num, ?_⟩
    intro t
    exact ((eventually_ge_atTop t).and ((eventually_ge_atTop (0:ℝ)).and
      (hp.eventual_bound pp he (show (0:ℝ) < 1 by norm_num)))).exists

theorem join_iff_positive (hp : Rate P α) (hn : Rate N α) (ha : 0 ≤ α)
    (pp : ∀ u v, u ≤ v → 0 ≤ P u v) (pn : ∀ u v, u ≤ v → 0 ≤ N u v) :
    Cofinal (join P N) ↔ Cofinal P := by
  have hj := hp.join_of_both hn pp pn
  rw [hj.cofinal_iff ha (fun u v h => le_min (pp u v h) (pn u v h)),
    hp.cofinal_iff ha pp]

/-- A cofinal bound just on the join upgrades to simultaneous bounds
for the join and net at every sufficiently late start of any fixed width. -/
theorem eventual_both_of_join (hp : Rate P α) (hn : Rate N α) (ha : 0 ≤ α)
    (pp : ∀ u v, u ≤ v → 0 ≤ P u v) (pn : ∀ u v, u ≤ v → 0 ≤ N u v)
    (hc : Cofinal (join P N)) {η δ : ℝ} (he : 0 < η) (hd : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, join P N u ((1+δ)*u) ≤ Real.exp (η*u) ∧
      net P N u ((1+δ)*u) ≤ Real.exp (η*u) := by
  have hz := (hp.cofinal_iff ha pp).mp ((join_iff_positive hp hn ha pp pn).mp hc)
  subst α
  filter_upwards [hp.eventual_bound pp he hd, eventually_ge_atTop (0:ℝ)] with u h hu
  have huv : u ≤ (1+δ)*u := by nlinarith
  exact ⟨(min_le_left _ _).trans h, max_le (le_trans (sub_le_self _ (pn u _ huv)) h)
      (Real.exp_nonneg _)⟩

end FieldTarget.ShortWindow
