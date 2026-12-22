import GreenInsideClasses
import GreenWordFailure

/-! Compare delayed choices against the two constant choices. Each of the
constant choices uses the original full exposure of every prime. -/
noncomputable section
namespace GreenInsideChoice
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenPrimeGram
open GreenInsideMean GreenInsideClasses GreenTraffic GreenReverseBudget
open GreenWordFailure (Runs)

variable (P : PlaceChoices)

def full (f : ℕ → ℝ) (u v : ℝ) :=
  (∑ p ∈ indices (s u v), f p * GreenPrimeTest.exposure u v (fun _ => 1) p) / 2
def held (u v : ℝ) := max (full (green P) u v) (full (turn P) u v)
def chosen (u v : ℝ) := I P 1 u v + C P (-1) u v
def advantage (u v : ℝ) := chosen P u v - held P u v

include P in
theorem unsplit (f : ℕ → ℝ) (u v : ℝ) : full f u v =
    (∑ p ∈ indices (s u v), f p * weight P 1 u v p) / 2 +
    (∑ p ∈ indices (s u v), f p * weight P (-1) u v p) / 2 := by
  rw [full,← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_add,split_weight]

theorem versus (u v : ℝ) :
    value P 1 u v = 2 * (chosen P u v - full (turn P) u v) ∧
    value P (-1) u v = 2 * (chosen P u v - full (green P) u v) := by
  obtain ⟨h₁,h₂⟩ := contrasts P u v
  have ht : full (turn P) u v = C P 1 u v + C P (-1) u v := unsplit P _ _ _
  have hg : full (green P) u v = I P 1 u v + I P (-1) u v := unsplit P _ _ _
  rw [h₁,h₂,ht,hg,chosen]
  constructor <;> ring

theorem difference (u v : ℝ) : bill P u v = 2 * advantage P u v := by
  rw [bill,(versus P u v).1,(versus P u v).2,advantage,held]
  rcases le_total (full (green P) u v) (full (turn P) u v) with h|h
  · rw [max_eq_right h,min_eq_left (by linarith)]
  · rw [max_eq_left h,min_eq_right (by linarith)]

theorem exact_price {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v = 2 * advantage P u v + loss P u v := by
  linarith only [difference P u v,exact_bill P hu hv]

theorem criterion : CofinalGreenRankArea P ↔ small (advantage P) := by
  rw [GreenInsideMean.criterion P]
  constructor
  · exact transfer (by norm_num : (0:ℝ)<1/2)
      (fun {u v} _ _ => by rw [difference]; linarith)
  · exact transfer (by norm_num : (0:ℝ)<2)
      (fun _ _ => (difference P _ _).le)

/-- Both effects occur on the same late windows with the same exponent. -/
def Persistent (κ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u ≥ t,
    Real.exp (κ*u) < advantage P u ((1+δ)*u) ∧
    Runs 1 κ δ u ∧ Runs (-1) κ δ u

theorem failure (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ Persistent P κ := by
  rw [criterion P] at bad
  unfold small at bad
  push Not at bad
  obtain ⟨κ,hk,hk',h⟩ := bad
  refine ⟨κ,hk,hk',?_⟩
  intro δ hd
  obtain ⟨t,ht⟩ := h δ hd
  obtain ⟨t',ht'⟩ := h (δ/2) (by positivity)
  refine ⟨max (max t t') (max 0 ((2+δ)/δ)),?_⟩
  intro u hu
  obtain ⟨hl,hr⟩ := max_le_iff.mp hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  obtain ⟨hu0,hbuffer⟩ := max_le_iff.mp hr
  refine ⟨ht u h₁,GreenWordFailure.inner P hk hk' hd hu0 hbuffer ?_⟩
  have ha := ht' (u+1) (by linarith)
  have hv : u+1 ≤ (1+δ/2)*(u+1) := by nlinarith
  have hb := (band P (by linarith : 0 ≤ u+1) hv).2
  rw [difference] at hb
  linarith only [ha,hb,Real.exp_pos (κ*(u+1))]

#print axioms unsplit
#print axioms versus
#print axioms difference
#print axioms exact_price
#print axioms criterion
#print axioms failure
end GreenInsideChoice
