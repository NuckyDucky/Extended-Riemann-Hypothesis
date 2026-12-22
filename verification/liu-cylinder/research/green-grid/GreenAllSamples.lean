import GreenSquareSampling

/-! Uniform quantifiers permit the choice of a different sampling rule on
each window. The comparison only uses the age of each actual sample. -/
noncomputable section
namespace GreenAllSamples
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenPreviousSigns GreenReverseBudget GreenSparseRead GreenSquareSampling
open GreenSampleDrift (sample)

def allowed (u v : ℝ) (g : ℕ → ℕ) : Prop :=
  (∀ k, g k ≤ k) ∧ ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ Real.exp (u/2)

theorem id_allowed {u v : ℝ} (hu : 0 ≤ u) : allowed u v id := by
  refine ⟨fun k => le_rfl,fun k _ => ?_⟩
  simpa using Real.one_le_exp (show 0 ≤ u/2 by linarith)

variable (P : PlaceChoices)

theorem lower {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) {g : ℕ → ℕ} (hg : allowed u v g) :
    area P u v - 4*(u+3) ≤ price g u v ∧
    2 * (area P u v - 4*(u+3)) ≤ R u v (sample P g) := by
  have h := GreenSquareSampling.joint P g hg.1 hu hv hg.2
  have he := GreenSquareSampling.linear (u := u) (hu.trans hv)
  constructor
  · linarith only [(abs_le.mp h.2.1).2,he]
  · linarith only [GreenSignPrice.sharp_upper u v (sample P g) P hu hv,h.1,he]

theorem upper {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) {g : ℕ → ℕ} (hg : allowed u v g) :
    price g u v ≤ 4*area P u v + 4*(u+3) ∧
    |R u v (sample P g)| ≤ 4*area P u v + 4*(u+3) := by
  have h := GreenSquareSampling.joint P g hg.1 hu hv hg.2
  have he := GreenSquareSampling.linear (u := u) (hu.trans hv)
  have hr := GreenSignEnvelope.area_bound u v (sample P g) P hu hv
  have ha := (abs_nonneg _).trans hr
  constructor
  · linarith only [(abs_le.mp h.2.1).1,he,ha]
  · linarith only [hr,hu]

/-- A single good window works for every allowed choice simultaneously. -/
theorem common (good : CofinalGreenRankArea P) :
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t, 0 ≤ u ∧
      ∀ g, allowed u ((1+δ)*u) g →
        price g u ((1+δ)*u) ≤ Real.exp (κ*u) ∧
        |R u ((1+δ)*u) (sample P g)| ≤ Real.exp (κ*u) := by
  have h₁ : small (fun u v => 4 * area P u v) :=
    transfer (g := area P) (by norm_num : (0:ℝ)<4) (fun _ _ => le_rfl) good
  have h₂ : small (fun u v => 4 * area P u v + 4*(u+3)) :=
    linear_error (fun _ _ => le_rfl) h₁
  intro κ hk hk'
  obtain ⟨δ,hd,H⟩ := h₂ κ hk hk'
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨u,hu,h⟩ := H (max t 0)
  obtain ⟨ht,h₀⟩ := max_le_iff.mp hu
  have hv : u ≤ (1+δ)*u := by linarith [mul_nonneg hd.le h₀]
  refine ⟨u,ht,h₀,fun g hg => ?_⟩
  exact ⟨(upper P h₀ hv hg).1.trans h, (upper P h₀ hv hg).2.trans h⟩

/-- Failure forces both bills over budget for every eligible clock on every
sufficiently late window of each fixed proportional width. -/
theorem forced (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u ≥ t, 0 ≤ u ∧
      ∀ g, allowed u ((1+δ)*u) g →
        Real.exp (κ*u) < price g u ((1+δ)*u) ∧
        2 * Real.exp (κ*u) < R u ((1+δ)*u) (sample P g) := by
  have hn : ¬ small (fun u v => area P u v - 4*(u+3)) := by
    intro h
    apply bad
    refine linear_error (f := area P) ?_ h
    intro u v _ _
    exact le_of_eq (sub_add_cancel _ _).symm
  unfold small at hn
  push Not at hn
  obtain ⟨κ,hk,hk',H⟩ := hn
  refine ⟨κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := H δ hd
  refine ⟨max t 0,fun u hu => ?_⟩
  obtain ⟨h₁,h₀⟩ := max_le_iff.mp hu
  have hv : u ≤ (1+δ)*u := by linarith [mul_nonneg hd.le h₀]
  refine ⟨h₀,fun g hg => ?_⟩
  have h := ht u h₁
  exact ⟨h.trans_le (lower P h₀ hv hg).1,
    (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ)<2)).trans_le (lower P h₀ hv hg).2⟩

/-- Even allowing a different rule and the cheaper of the two tests per
window gives exactly the original criterion. -/
theorem adaptive : CofinalGreenRankArea P ↔
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t, ∃ g,
      allowed u ((1+δ)*u) g ∧ (price g u ((1+δ)*u) ≤ Real.exp (κ*u) ∨
        R u ((1+δ)*u) (sample P g) ≤ Real.exp (κ*u)) := by
  constructor
  · intro h κ hk hk'
    obtain ⟨δ,hd,H⟩ := common P h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨u,hu,h₀,H'⟩ := H t
    exact ⟨u,hu,id,id_allowed h₀,Or.inl (H' _ (id_allowed h₀)).1⟩
  · intro h
    by_contra bad
    obtain ⟨κ,hk,hk',H⟩ := forced P bad
    obtain ⟨δ,hd,H'⟩ := h κ hk hk'
    obtain ⟨t,ht⟩ := H δ hd
    obtain ⟨u,hu,g,hg,hh⟩ := H' t
    obtain ⟨hp,hr⟩ := (ht u hu).2 g hg
    exact hh.elim (not_le.mpr hp) (fun hle => by linarith only [hle,hr,Real.exp_pos (κ*u)])

#print axioms id_allowed
#print axioms lower
#print axioms upper
#print axioms common
#print axioms forced
#print axioms adaptive
end GreenAllSamples
