import GreenInsideChoice

/-! The lower bound on the common prime subtotal and the upper bound on
the chosen sum must hold on the very same windows. -/
noncomputable section
namespace GreenInsideBudget
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenInsideChoice GreenInsideOut
open GreenInsideClasses GreenInsideMean GreenTraffic GreenReverseBudget

variable (P : PlaceChoices) {u v B L η : ℝ}

theorem total (u v : ℝ) :
    plain P u v = full (green P) u v + 2 * full (turn P) u v := by
  have ht : full (turn P) u v = C P 1 u v + C P (-1) u v := unsplit P _ _ _
  have hg : full (green P) u v = I P 1 u v + I P (-1) u v := unsplit P _ _ _
  rw [← reunite P u v,ht,hg]
  ring

theorem benchmark (u v : ℝ) : plain P u v / 3 ≤ held P u v := by
  rw [total,held]
  linarith only [le_max_left (full (green P) u v) (full (turn P) u v),
    le_max_right (full (green P) u v) (full (turn P) u v)]

theorem overshoot (h : L < advantage P u v) (ht : 3 * B - η ≤ plain P u v) :
    B + L - η / 3 < chosen P u v := by
  rw [advantage] at h
  linarith only [h,ht,benchmark P u v]

theorem upper (hu : 0 ≤ u) (hv : u ≤ v)
    (ht : 3 * B - η ≤ plain P u v) (hz : chosen P u v ≤ B + L) :
    area P u v ≤ 2 * L + 2 * η / 3 + allowance := by
  have h := exact_price P hu hv
  rw [advantage] at h
  linarith only [h,(bounded_loss P hu hv).2,benchmark P u v,ht,hz]

/-- One pair of bounds at cofinally many starts is enough. The reference,
upper allowance, and deficit may depend on the chosen start. -/
def Prices : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t,
    ∃ B L η : ℝ, 3 * B - η ≤ plain P u ((1+δ)*u) ∧
    chosen P u ((1+δ)*u) ≤ B + L ∧ L + η / 3 ≤ Real.exp (κ*u)

theorem sufficient (h : Prices P) : CofinalGreenRankArea P := by
  rw [GreenInsideChoice.criterion]
  intro κ hk hk'
  obtain ⟨δ,hd,hp⟩ := h κ hk hk'
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨u,hu,B,L,η,ht,hz,he⟩ := hp t
  refine ⟨u,hu,le_of_not_gt fun hgt => ?_⟩
  linarith only [overshoot P hgt ht,he,hz]

/-- The calibrated version forces at least one class excess. -/
theorem calibrated {a b : ℝ} (h : L < advantage P u v) (ht : 3 * (a+b) - η ≤ plain P u v) :
    L / 2 - η / 6 < I P 1 u v - a ∨ L / 2 - η / 6 < C P (-1) u v - b := by
  have he := overshoot P h ht
  rw [chosen] at he
  by_contra! hle
  linarith only [hle.1,hle.2,he]

#print axioms total
#print axioms benchmark
#print axioms overshoot
#print axioms upper
#print axioms sufficient
#print axioms calibrated
end GreenInsideBudget
