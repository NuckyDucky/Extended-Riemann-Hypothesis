import GreenBalanceTransfer
import GreenShiftChoice

/-! The exact late-window quantifiers, including adaptive backward choice.
The only asymptotic assumption used by the reverse theorems is the failure
of the indicated green-area budget. -/
noncomputable section
namespace GreenReverseBudget
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenBalanceTransfer GreenWindowTensor
open SuperZetaResearch.LiuComparison
open GreenShift GreenShiftArea GreenShiftChoice GreenInkTensor

def small (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    f U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem transfer {f g : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → f a b ≤ C * g a b) (hg : small g) : small f := by
  intro κ hk hk'
  have hh : 0 < κ/2 := by linarith
  obtain ⟨δ,hd,H⟩ := hg (κ/2) hh (by linarith)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨u,hu,hg'⟩ := H (max t (max 0 (Real.log C / (κ/2))))
  have h₀ := (le_max_right _ _).trans hu
  have h₁ := (le_max_left _ _).trans h₀
  have h₂ := (div_le_iff₀ hh).mp ((le_max_right _ _).trans h₀)
  refine ⟨u,(le_max_left _ _).trans hu,?_⟩
  have hle : u ≤ (1+δ)*u := by linarith [mul_nonneg hd.le h₁]
  refine (h h₁ hle).trans ((mul_le_mul_of_nonneg_left hg' hC.le).trans ?_)
  rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h₂]

theorem equivalence (P : PlaceChoices) (f : ℝ → ℝ → ℝ) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r)
    (h : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → l * area P a b ≤ f a b ∧ f a b ≤ r * area P a b) :
    CofinalGreenRankArea P ↔ small f := by
  constructor
  · exact transfer hr (fun ha hab => (h ha hab).2)
  · exact transfer (inv_pos.mpr hl) (fun ha hab => (le_inv_mul_iff₀ hl).mpr (h ha hab).1)

theorem fit_iff (P : PlaceChoices) :
    CofinalGreenRankArea P ↔ small (fun a b => fit a b / 2) := by
  apply equivalence P _ (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)
  intro a b ha hab
  rw [one_mul]
  exact sandwich P ha hab

theorem shift_iff (P : PlaceChoices) {t : ℝ} (ht : 0 < t) :
    CofinalGreenRankArea P ↔ small (fun a b => Imin a b t) := by
  apply equivalence P _ (sub_pos.mpr (rho_lt_one ht)) (by norm_num : (0:ℝ)<1)
  intro a b ha hab
  rw [one_mul, area_eq_full_window P ha hab]
  exact GreenShiftArea.bounds ha hab ht

/-- Every window may choose a different finite menu of lags. -/
theorem adaptive_iff (P : PlaceChoices) (S : ℝ → ℝ → Finset ℝ) {r : ℝ} (hr : r < 1)
    (hs : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (∀ t ∈ S a b, 0 < t) ∧ R (S a b) ≤ r) :
    CofinalGreenRankArea P ↔ small (fun a b => Cmin (S a b) a b) := by
  apply equivalence P _ (sub_pos.mpr hr) (by norm_num : (0:ℝ)<1)
  intro a b ha hab
  have hn : 0 ≤ area P a b := by
    rw [read_area P ha hab]
    exact div_nonneg (sub_nonneg.mpr (abs_net _ _)) (by norm_num)
  obtain ⟨ht,hR⟩ := hs ha hab
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left hR 1) hn
  rw [one_mul, area_eq_full_window P ha hab] at *
  have e := GreenShiftChoice.bounds _ ht (hR.trans_lt hr) ha hab
  exact ⟨h₁.trans e.1,e.2⟩

theorem failure (P : PlaceChoices) :
    ¬ CofinalGreenRankArea P ↔
      ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > 0, ∃ t : ℝ, ∀ U ≥ t,
        Real.exp (κ*U) < area P U ((1+δ)*U) := by
  unfold CofinalGreenRankArea
  push Not
  rfl

theorem tensor_test (P : PlaceChoices) {a b B : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : 0 ≤ B) :
    B < area P a b ↔
      4*B*(B+|net a b|) < lorentz (outer (q a b) (q a b)) := by
  rw [tensor_area P ha hab]
  have hn : 0 ≤ area P a b := by
    rw [read_area P ha hab]
    exact div_nonneg (sub_nonneg.mpr (abs_net _ _)) (by norm_num)
  have hh := abs_nonneg (net a b)
  constructor
  · intro h
    have hp : 0 < area P a b + B + |net a b| := by linarith
    nlinarith only [mul_pos (sub_pos.mpr h) hp]
  · intro h
    by_contra! e
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr e)
      (add_nonneg (add_nonneg hn hb) hh)]

theorem gram_test (P : PlaceChoices) {a b B : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : 0 ≤ B) :
    B < area P a b ↔
      4*B*(B+|net a b|) + GreenWaveEnergy.energy (GreenWaveCell.s a b)
        (GreenWaveCell.h a b) (fun i => |GreenWaveCell.X i|) < gram a b := by
  rw [gram_split P ha hab, add_lt_add_iff_right, tensor_test P ha hab hb]

theorem both_fresh (P : PlaceChoices) {a b B t : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (ht : 0 < t) (bad : B < area P a b) :
    (1-rho t)*B < I exactTraceReading a b t ∧
    (1-rho t)*B < I (fun u => -exactTraceReading u) a b t := by
  rw [area_eq_full_window P ha hab] at bad
  have h := (mul_lt_mul_of_pos_left bad (sub_pos.mpr (rho_lt_one ht))).trans_le
    (GreenShiftArea.bounds ha hab ht).1
  unfold Imin at h
  exact lt_min_iff.mp h

theorem all_menus (P : PlaceChoices) {a b B : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (bad : B < area P a b) (S : Finset ℝ)
    (hs : ∀ t ∈ S, 0 < t) (hr : R S < 1) :
    (1-R S)*B < Cmin S a b := by
  rw [area_eq_full_window P ha hab] at bad
  exact (mul_lt_mul_of_pos_left bad (sub_pos.mpr hr)).trans_le
    (GreenShiftChoice.bounds S hs hr ha hab).1

/-- A lower exponent for the adaptive bill forces the remaining fraction
of the geometric estimate to be exponentially small. -/
theorem clearance (P : PlaceChoices) {a b κ eta : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (bad : Real.exp (κ*a) < area P a b) (S : Finset ℝ)
    (hs : ∀ t ∈ S, 0 < t) (cheap : Cmin S a b ≤ Real.exp (eta*a)) :
    1-R S < Real.exp (-(κ-eta)*a) := by
  by_cases hr : R S < 1
  · rw [show -(κ-eta)*a = eta*a-κ*a by ring, Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)]
    exact (all_menus P ha hab bad S hs hr).trans_le cheap
  · exact lt_of_le_of_lt (sub_nonpos.mpr (not_lt.mp hr)) (Real.exp_pos _)

#print axioms transfer
#print axioms equivalence
#print axioms fit_iff
#print axioms shift_iff
#print axioms adaptive_iff
#print axioms failure
#print axioms tensor_test
#print axioms gram_test
#print axioms both_fresh
#print axioms all_menus
#print axioms clearance
end GreenReverseBudget
