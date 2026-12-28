import EnvelopeValues

/-! ## A positive report requires a hidden distinction before reduction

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

open OrbArithmetic.Channel (widthGain)

variable [Fintype ι] {x : ℝ} {f : E → X}

omit [IsGalois ℚ K] [NeZero n] in
lemma surplus_nonpos (t : Low Q E) (h : fullCount t ≤ Q.q) : surplus t ≤ 0 := by
  have hc : 0 < fullCount t := Nat.card_pos
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Cell.width_mono le_sup_left))
    (sub_nonpos.mpr (log_le_log (by positivity) (by exact_mod_cast h)))

/-- For positive gain, at least one low must contain strictly more
than q different full values, and its copying width must be positive. -/
theorem necessary (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e')
    (pos : 0 < jointGain (H.restrict i) J V a n f) :
    ∃ j, 0 < widthGain (a j) ∧ Q.q < fullCount (a j) := by
  have h := pos.trans_le (values pf red adm f hf)
  rw [lt_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n),zero_mul] at h
  obtain ⟨j,hj⟩ : ∃ j, 0 < surplus (a j) := by
    by_contra! he
    exact h.not_ge (Finset.sum_nonpos fun j _ => he j)
  refine ⟨j,?_,lt_of_not_ge fun ht => hj.not_ge (surplus_nonpos _ ht)⟩
  have hw : 0 ≤ widthGain (a j) := sub_nonneg.mpr (Cell.width_mono le_sup_left)
  exact lt_of_le_of_ne hw fun e => by
    rw [surplus,← e,zero_mul] at hj
    exact lt_irrefl _ hj

theorem nonpositive (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y)
    (small : ∀ j, fullCount (a j) ≤ Q.q)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f ≤ 0 :=
  (values pf red adm f hf).trans
    (div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun j _ => surplus_nonpos _ (small j))
      (by positivity))

theorem lost (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e')
    (pos : 0 < jointGain (H.restrict i) J V a n f) :
    ∃ j, 0 < widthGain (a j) ∧ Q.q < fullCount (a j) ∧
      ∃ e e', (a j).res e = (a j).res e' ∧ (a j).x e ≠ (a j).x e' := by
  obtain ⟨j,hj,hq⟩ := necessary pf red adm hf pos
  refine ⟨j,hj,hq,?_⟩
  by_contra! hinj
  have hi : Function.Injective (fun x : Set.range (a j).x => Q.res x.val) := by
    rintro ⟨x,e,rfl⟩ ⟨z,e',rfl⟩ eq
    exact Subtype.ext (hinj e e' eq)
  have small := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_zmod] at small
  exact hq.not_ge small

#print axioms necessary
#print axioms nonpositive
#print axioms lost
end OrbArithmetic.Envelope
