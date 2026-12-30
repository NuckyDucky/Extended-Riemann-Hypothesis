import EnvelopeGroup

/-! ## Every valid grouping still needs an oversized joint alphabet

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

variable {Γ : Type} [Fintype ι] [Fintype Γ] {x : ℝ}
namespace Grouping
variable (g : Grouping a Γ)
include g

theorem joint (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f ≤ (∑ u, g.allowance u) / n := by
  obtain ⟨ℓ,hl,α,ha,site_eq⟩ := at_dest s a
  have hv : V.withLows a ≤ expand V a α ℓ := by
    intro t e e' h
    exact ⟨h.1,fun j he => congrArg Q.res (h.2 j (he.trans (site_eq j).symm))⟩
  have h : FreeTag Q (expand V a α ℓ) y := remove adm hl ha
  have paid := (J.center_mono (sup_le_sup hv le_rfl)).trans
    ((FreeTag.cheap h (le_max_left 0 (s.m * Q.c + x))
      (fun j e => (adm.height j e).mono (le_max_right ..)) pf red f hf).trans
      (g.full_sum (H.restrict i) adm.low.holds site_eq))
  simp only [jointGain,allowance,mul_sub,Finset.sum_sub_distrib,g.charge_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [paid]

theorem necessary (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) {f : E → X}
    (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e')
    (pos : 0 < jointGain (H.restrict i) J V a n f) :
    ∃ u, 0 < g.width u ∧ Q.q^Fintype.card (g.Part u) < g.count u := by
  have h := pos.trans_le (g.joint pf red adm f hf)
  rw [lt_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n),zero_mul] at h
  obtain ⟨u,hu⟩ : ∃ u, 0 < g.allowance u := by
    by_contra! he
    exact h.not_ge (Finset.sum_nonpos fun u _ => he u)
  have hw : 0 ≤ g.width u := sub_nonneg.mpr (Cell.width_mono le_sup_left)
  refine ⟨u,lt_of_le_of_ne hw ?_,lt_of_not_ge ?_⟩
  · intro e
    rw [allowance,← e,zero_mul] at hu
    exact lt_irrefl _ hu
  intro e
  have hc : 0 < g.count u := Nat.card_pos
  have ht := log_le_log (by positivity : 0 < (g.count u:ℝ)) (Nat.cast_le.mpr e)
  rw [Nat.cast_pow,log_pow] at ht
  exact hu.not_ge (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr ht))

end Grouping

#print axioms Grouping.joint
#print axioms Grouping.necessary
end OrbArithmetic.Envelope
