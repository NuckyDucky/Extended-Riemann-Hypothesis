import EnvelopeRest
import EnvelopeSign

/-! ## Only the information hidden by reduction can pay for gain

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

variable {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A}
  {i : K →+* A} {J : ColdPrice (ZMod Q.q)} [IsGalois ℚ K]
  [Finite E] [Nonempty E] [NeZero n]
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

open OrbArithmetic.Channel (saving actual widthGain)
variable [Fintype ι] {α ℓ x : ℝ}

def partialFee (α ℓ : ℝ) (t : Low Q E) :=
  widthAt α ℓ t * (log (fullCount t) - log (Nat.card (Set.range t.res)))

/-- The price of a report plus the loss from unused residues can only
come from distinguishing full values that share their residue. -/
theorem split (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y)
    (hl : ℓ ∈ s.core.carrier) (ha : 3/4 < α)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f + saving a / n ≤ (∑ j, partialFee α ℓ (a j)) / n := by
  let W := expand V a α ℓ ⊔ View.copy finalSite f
  have hv : V ≤ W := le_sup_left.trans le_sup_left
  have hJ : J.center (W.withLows a) ≤ J.center W + ∑ j, rest α ℓ (a j) := by
    apply remainder (by linarith only [ha]) (s.core.pos_of_mem hl)
    · exact fun j => (adm.low.holds j).mono (View.center_mono hv)
    exact fun j _ _ rel => rel.1.1.2 j rfl
  have h₀ : V.withLows a ⊔ View.copy finalSite f ≤ W.withLows a := by
    rw [View.withLows_sup]
    exact View.withLows_mono _ (sup_le_sup le_sup_left le_rfl)
  have h := (J.center_mono h₀).trans (hJ.trans (add_le_add (price pf red adm hl ha f hf) le_rfl))
  have e : ∀ j, partialFee α ℓ (a j) = full α ℓ (a j) + rest α ℓ (a j) - Channel.actual (a j) := by
    intro j
    unfold partialFee full rest Channel.actual
    ring
  simp_rw [e]
  rw [jointGain,saving,charge,← add_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [h]

#print axioms split
end OrbArithmetic.Envelope
