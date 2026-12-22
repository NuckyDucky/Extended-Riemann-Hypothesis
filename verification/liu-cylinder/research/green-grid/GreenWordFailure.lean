import GreenWordCore
import GreenWordInterior

/-! A failure of the cofinal criterion forces long runs of both signs.
Every cell of each run lies in the window originally requested. -/
noncomputable section
namespace GreenWordFailure
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenWordCore GreenReverseBudget

theorem witness {a b t d : ℝ} {Q : ℕ} (ha : 0 ≤ a) (hb : a < b) (ht : 0 ≤ t)
    (hc : 2 * Real.exp (-a/2) * t < core d Q a b) :
    ∃ k ∈ s a b, ∀ j ∈ span Q k, t < d * Y j := by
  by_contra hn
  have he : (∑ i ∈ s a b, h a b i) = GreenStationary.T a b := by
    simpa only [GreenStationary.avg,mul_one,GreenStationary.total ha hb]
      using GreenStationary.rescale hb (fun _ => 1)
  apply (not_le.mpr hc)
  calc
    core d Q a b ≤ ∑ k ∈ s a b, h a b k * t := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (h_nonneg _ _ _)
      exact le_of_not_gt fun hgt => hn ⟨k,hk,(height_iff Q d k ht).mp hgt⟩
    _ ≤ 2 * Real.exp (-a/2) * t := by
      rw [← sum_mul,he,GreenStationary.T]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-b/2)]) ht

def H (κ u : ℝ) := Real.exp ((1/2+κ)*u)
def steps (κ u : ℝ) := ⌊H κ u / 100⌋₊

def Runs (d κ δ u : ℝ) : Prop :=
  ∃ a : ℕ, ∀ l ≤ steps κ u, a+l ∈ s u ((1+δ)*u) ∧ H κ u / 4 < d * X (a+l)

theorem scale (κ u : ℝ) :
    2 * Real.exp (-(u+1)/2) * (H κ u / 4) ≤ Real.exp (κ*u) / 2 := by
  rw [H,show 2 * Real.exp (-(u+1)/2) * (Real.exp ((1/2+κ)*u) / 4) =
        (Real.exp (-(u+1)/2) * Real.exp ((1/2+κ)*u)) / 2 by ring,← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem run {d κ δ u : ℝ} (hk : κ < 1/2) (hd : 0 < δ) (hu : 0 ≤ u)
    (ht : (2+δ)/δ ≤ u)
    (hc : Real.exp (κ*u) / 2 < core d (steps κ u) (u+1) ((1+δ/2)*(u+1))) :
    Runs d κ δ u := by
  have hv : u+1 < (1+δ/2)*(u+1) := by nlinarith
  obtain ⟨k,hk',hw⟩ := witness (by linarith : 0 ≤ u+1) hv
    (by unfold H; positivity : 0 ≤ H κ u / 4) ((scale κ u).trans_lt hc)
  obtain ⟨hl,hr⟩ := GreenWordInterior.inside hk hd hu ht hk'
  change ⌊Real.exp u⌋₊ + steps κ u ≤ k at hl
  refine ⟨k-steps κ u, ?_⟩
  intro l hle
  constructor
  · exact mem_Ico.mpr ⟨by omega,by omega⟩
  · have hj : k-steps κ u+l+1 ∈ span (steps κ u) k := mem_Icc.mpr ⟨by omega,by omega⟩
    simpa only [next_score] using hw _ hj

variable (P : PlaceChoices)
theorem inner {κ δ u : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) (hd : 0 < δ) (hu : 0 ≤ u)
    (ht : (2+δ)/δ ≤ u)
    (hbad : Real.exp (κ*(u+1)) < area P (u+1) ((1+δ/2)*(u+1))) :
    Runs 1 κ δ u ∧ Runs (-1) κ δ u := by
  have hv : u+1 < (1+δ/2)*(u+1) := by nlinarith
  have hband := (band P (steps κ u) (by linarith : 0 ≤ u+1) hv.le).2
  have hf : GreenWordBudget.fee (steps κ u) (u+1) ≤ Real.exp (κ*u)/2 :=
    GreenWordInterior.fee hu
  have he : Real.exp (κ*u) ≤ Real.exp (κ*(u+1)) := Real.exp_le_exp.mpr (by linarith)
  have hp : Real.exp (κ*u)/2 < price (steps κ u) (u+1) ((1+δ/2)*(u+1)) := by
    linarith only [hband,hf,he,hbad]
  rw [price,lt_min_iff] at hp
  exact ⟨run hk' hd hu ht hp.1,run hk' hd hu ht hp.2⟩

theorem forced (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u ≥ t,
      Runs 1 κ δ u ∧ Runs (-1) κ δ u := by
  change ¬ small (area P) at bad
  unfold small at bad
  push Not at bad
  obtain ⟨κ,hk,hk',h⟩ := bad
  refine ⟨κ,hk,hk',?_⟩
  intro δ hd
  obtain ⟨t,ht⟩ := h (δ/2) (by positivity)
  refine ⟨max t (max 0 ((2+δ)/δ)),?_⟩
  intro u hu
  obtain ⟨hut,hrest⟩ := max_le_iff.mp hu
  obtain ⟨hu0,hbound⟩ := max_le_iff.mp hrest
  exact inner P hk hk' hd hu0 hbound (ht (u+1) (by linarith))

#print axioms witness
#print axioms scale
#print axioms run
#print axioms inner
#print axioms forced
end GreenWordFailure
