import WingCone
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Wall

/-! ## Move only the input corner, preserve the controller and the fan

Adapted from Resonance/Geometry/{Defs,Support,Mirror}, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
At scale B the new horizontal coordinate is W/B². The gap separation is only of order B⁻²⁰⁰.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
variable {q : ℕ} (p : Params q)

/-- Sites of K₀. -/
def rim : Finset Plane := {0, !₂[-p.W, 0], !₂[p.eta * p.W, p.W]}

/-- Input sites. -/
def inputs₀ : Finset Plane := insert p.lowerSite p.rim

/-- Input holding cell. -/
def inputCell : Cell := Cell.hull p.inputs₀

theorem zero_mem_inputs₀ : 0 ∈ p.inputs₀ := by simp [inputs₀, rim]

theorem Kcom_le_inputCell : p.Kcom ≤ p.inputCell := by
  suffices h : p.common ⊆ p.inputs₀ from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, inputs₀, rim]

lemma input_wall (P : Plane) :
    p.W * (p.eta * P 0 + P 1) ≤ p.inputCell.support P := by
  have tip : !₂[p.eta * p.W, p.W] ∈ p.inputCell := Cell.mem_hull (by simp [inputs₀, rim])
  have hx := p.inputCell.inner_le_support tip P
  simp only [plane_inner] at hx
  simp at hx
  linarith only [hx]

attribute [local irreducible] W extent
variable {P : Plane}

theorem input_slope (h : p.eta ≤ P 0) (hI : p.inputCell.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  have hp := p.eta_pos.trans_le h
  have hl : p.eta * P 0 / 2 ≤ p.eta * P 0 + P 1 := by
    have hsmall : 2 * p.g ≤ p.eta / 2 := by pulse_bound p
    linarith only [(le_div_iff₀ hp).mp hs, mul_le_mul_of_nonneg_right hsmall hp.le]
  have := (mul_le_mul_of_nonneg_left hl p.W_pos.le).trans ((p.input_wall P).trans hI)
  exact (not_le_of_gt (show p.B ^ 4 < p.W * (p.eta * P 0 / 2) by pulse_bound p [h])) this

/-- Pulse input and controller sites are admissible for the mirror estimate. -/
theorem wingData {q : ℕ} (p : Params q) :
    Reflection.Wing.Corners p.eta p.T p.rim p.inputs₀ p.Ssites where
  lo := p.eta_pos.le
  hi := by pulse_bound p
  one_le := by pulse_bound p
  origin := by simp [rim]
  subset := Finset.subset_insert _ _
  upper := by simp [rim, p.W_pos.le]
  zero_cone P hP hcone := by
    intro x hx
    simp only [rim, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simpa [plane_inner] using (mul_nonneg hP.le p.W_pos.le)
    · simp [plane_inner]
      linarith only [mul_le_mul_of_nonneg_right hcone p.W_pos.le]
  same_support P _ hcone x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨0, by simp [rim], ?_⟩
      simp [plane_inner, lowerSite]
      linarith only [mul_le_mul_of_nonneg_left hcone p.W_pos.le]
    · exact ⟨x, hx', le_rfl⟩
  shared := p.zero_mem_Ssites
  lower := by
    have he : 0 ≤ p.extent := by unfold extent; exact pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites, common, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp [upTip, lowerSite, p.W_pos.le, pow_nonneg p.B_pos.le, he]
  axis := by
    have ht : p.T ≤ p.extent := by pulse_bound p unfold [extent]
    refine ⟨-p.extent, p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites], ?_⟩
    have hw : p.W ≤ p.extent := by pulse_bound p unfold [extent]
    have he : 0 ≤ p.extent := p.W_pos.le.trans hw
    have htip : p.eta * p.W ≤ p.extent := by pulse_bound p unfold [extent]
    have hn := mul_nonneg p.eta_pos.le p.W_pos.le
    simp [rim, he, hw, htip, (neg_nonpos.mpr he).trans hn,
      (neg_nonpos.mpr p.W_pos.le).trans he]

#print axioms input_slope
#print axioms wingData
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
