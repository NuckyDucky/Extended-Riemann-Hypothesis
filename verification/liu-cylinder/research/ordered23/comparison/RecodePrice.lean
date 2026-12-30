import Margin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
/- The test below uses the centered price and final-copy definitions
of OpenAI math, Comparison/Gain and Label/CenteredPrice, Apache-2.0. -/
import Fine
import AxisLayerDensity
import CylinderCeiling
import MultiGrid
import RecoveredView
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

variable {E ι : Type} [Finite E] [Fintype ι] {n r : ℕ} {Q : DigitPrime K}
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E) (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) (z : Fin r → E → 𝓞 K)

/-- Old information includes the low readings already at the final site. -/
def Factors : Prop :=
  ∀ e f, (V.withLows lows).rel finalSite e f →
    (∀ j, y j e = y j f) → ∀ k, z k e = z k f

omit [Finite E] in
theorem recode_le (h : Factors V lows y z) :
    V.withFinal lows z ≤ V.withFinal lows y := by
  rw [View.le_def]
  intro s e f
  simp only [View.withFinal,View.rel_sup,View.rel_copy,funext_iff]
  rintro ⟨old,hy⟩
  refine ⟨old,fun hs => ?_⟩
  subst s
  exact h _ _ old (hy rfl)

theorem total_le [NeZero n] [NeZero r] (h : Factors V lows y z) :
    r * gain H J V lows z ≤ n * gain H J V lows y := by
  have pos (m : ℕ) [NeZero m] : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [gain,gain,mul_div_cancel₀ _ (pos r),mul_div_cancel₀ _ (pos n)]
  exact sub_le_sub (sub_le_sub (J.center_mono (recode_le V lows y z h)) le_rfl) le_rfl

theorem gain_le (z' : Fin n → E → 𝓞 K) (h : Factors V lows y z') :
    gain H J V lows z' ≤ gain H J V lows y := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sub_le_sub (sub_le_sub (J.center_mono (recode_le V lows y z' h)) le_rfl) le_rfl

theorem needs_split (z' : Fin n → E → 𝓞 K)
    (profit : gain H J V lows y < gain H J V lows z') :
    ∃ e f, (V.withLows lows).rel finalSite e f ∧
      (∀ j, y j e = y j f) ∧ ∃ k, z' k e ≠ z' k f := by
  have h : ¬ Factors V lows y z' := fun a => profit.not_ge (gain_le H J V lows y z' a)
  unfold Factors at h
  push Not at h
  exact h

theorem scalar_same (c : Fin n → 𝓞 K) (hc : ∀ j, c j ≠ 0) :
    gain H J V lows (fun j => c j • y j) = gain H J V lows y := by
  apply le_antisymm
  · apply gain_le
    intro e f _ eq j
    simp only [Pi.smul_apply,eq]
  · apply gain_le
    intro e f _ eq j
    exact mul_left_cancel₀ (hc j) (eq j)

#print axioms total_le
#print axioms needs_split
#print axioms scalar_same
end Orbit23
