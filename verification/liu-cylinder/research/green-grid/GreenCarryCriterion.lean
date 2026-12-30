import GreenCarryCost
import GreenHeldTurns
import GreenReverseBudget

/-! One paint on the actual cylinder. A bounded wrong-sign bill leaves
only a signed turn sum. With the green-only reading one must also keep
the correction inside the gaps. -/
noncomputable section
namespace GreenCarryCriterion
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenPrimeTest
open GreenPreviousSigns GreenRankCarry GreenSignTurns GreenWindowTensor GreenReverseBudget

variable (P : PlaceChoices)

/-- The readout may vary by window. The same readout is used on both sides. -/
theorem criterion (W : ℝ → ℝ → History) {C : ℝ}
    (hf : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → wrong u v (W u v) ≤ C) :
    CofinalGreenRankArea P ↔ small (fun u v => R u v (W u v)) := by
  constructor
  · exact transfer (g := area P) (by norm_num : (0:ℝ)<4)
      (fun {u v} hu hv => (le_abs_self _).trans
        (GreenSignEnvelope.area_bound u v (W u v) P hu hv))
  · intro hs κ hk hk'
    obtain ⟨δ,hd,H⟩ := hs κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨u,hu,hr⟩ := H (max t (max 0 (2*C/κ)))
    obtain ⟨ht,h⟩ := max_le_iff.mp hu
    obtain ⟨h₀,h₁⟩ := max_le_iff.mp h
    have hv : u ≤ (1+δ)*u := by linarith [mul_nonneg hd.le h₀]
    have hc := (div_le_iff₀ hk).mp h₁
    refine ⟨u,ht,(GreenSignPrice.sharp_upper _ _ (W u ((1+δ)*u)) P h₀ hv).trans ?_⟩
    linarith only [hf h₀ hv, hc, hr, Real.add_one_le_exp (κ*u)]

theorem joint {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v ≤ 32 * (Real.exp (-u/4) - Real.exp (-v/4)) +
      (∑ k ∈ s u v, GreenSignTurns.prefix u v (k+1) * jump (paint P) k) / 2 := by
  rw [← by_parts _ _ _ hv]
  exact (GreenSignPrice.sharp_upper _ _ (paint P) P hu hv).trans
    (add_le_add_left (GreenCarryCost.full P hu hv) _)

theorem cofinal : CofinalGreenRankArea P ↔ small (fun u v => R u v (paint P)) := by
  apply criterion P (fun _ _ => paint P) (C := 32)
  intro u v hu hv
  have hx : Real.exp (-u/4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith only [GreenCarryCost.uniform P hu hv,hx]

def turns (u v : ℝ) :=
  ∑ k ∈ s u v, GreenSignTurns.prefix u v (k+1) * jump (paint P) k

theorem cofinal_turns : CofinalGreenRankArea P ↔ small (turns P) := by
  rw [cofinal P]
  have he : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → R u v (paint P) = turns P u v :=
    fun _ hv => by_parts _ _ _ hv
  constructor
  · exact transfer (by norm_num : (0:ℝ)<1) (fun hu hv => by rw [he hu hv, one_mul])
  · exact transfer (by norm_num : (0:ℝ)<1) (fun hu hv => by rw [he hu hv, one_mul])

theorem failure (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u : ℝ, t ≤ u →
      Real.exp (κ*u) < turns P u ((1+δ)*u) := by
  rw [cofinal_turns P] at bad
  unfold small at bad
  push Not at bad
  exact bad

def greenTurns (u v : ℝ) := ∑ k ∈ GreenHeldTurns.green P u v,
  GreenSignTurns.prefix u v (k+1) * jump (held P) k

def correction (u v : ℝ) := ∑ k ∈ s u v,
  if orient k = label (held P) k then 0 else 2 * m u v k * |witness u v k|

theorem green_exact {u v : ℝ} (hv : u ≤ v) :
    greenTurns P u v + correction P u v = fit u v := by
  unfold greenTurns correction
  rw [← GreenHeldTurns.updates _ _ _ hv, ← GreenSignEnvelope.gap]
  ring

theorem green_live {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    0 ≤ greenTurns P u v + correction P u v - turns P u v ∧
    greenTurns P u v + correction P u v - turns P u v ≤ 128 * Real.exp (-u/4) := by
  unfold turns
  rw [green_exact P hv, ← by_parts _ _ _ hv]
  exact ⟨sub_nonneg.mpr ((le_abs_self _).trans (GreenSignEnvelope.envelope _ _ _)),
    (le_abs_self _).trans (GreenCarryCost.same_mark P hu hv).2⟩

theorem green_cofinal : CofinalGreenRankArea P ↔
    small (fun u v => greenTurns P u v + correction P u v) := by
  apply equivalence P _ (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<4)
  intro u v hu hv
  rw [green_exact P hv]
  obtain ⟨a,b⟩ := GreenBalanceTransfer.sandwich P hu hv
  constructor <;> linarith

#print axioms criterion
#print axioms joint
#print axioms cofinal
#print axioms cofinal_turns
#print axioms failure
#print axioms green_exact
#print axioms green_live
#print axioms green_cofinal
end GreenCarryCriterion
