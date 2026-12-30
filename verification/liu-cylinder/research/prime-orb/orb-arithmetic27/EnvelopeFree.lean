import EnvelopeTag
import EnvelopeScale
import WidthBelow

/-! ## Free tags cannot produce positive gain at any height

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

lemma FreeTag.cheap {u : ℝ} (tag : FreeTag Q V y) (hu : 0 ≤ u)
    (height : ∀ j e, WidthLE (y j e) u) (pf : H.ProductFormulaAt i)
    (red : IsReduction (H.global i) Q.res J) (f : E → X)
    (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    J.center (V ⊔ View.copy finalSite f) ≤ (H.restrict i).center V := by
  obtain ⟨p, hp⟩ := cofinal Q.prime_q
  let L := Scale.large Q.q p
  let r := fun t : Scale Q.q p => (t.m:ℝ) * (Q.c/2)
  have big : Tendsto r L atTop := Scale.tendsto_m_real.atTop_mul_const (by have := Q.c_pos; positivity)
  have lim : Tendsto (fun t : Scale Q.q p => 1/(t.m:ℝ) + exp (-r t)/2) L (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (show Tendsto (fun t : Scale Q.q p => (t.m:ℝ)) L atTop from Scale.tendsto_m_real)).add
      ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp big)).div_const 2)
  let low : Empty → Low Q E := Empty.elim
  suffices jointGain (H.restrict i) J V low n f ≤ 0 by
    rw [jointGain,charge,Fintype.sum_empty,sub_zero,div_le_iff₀
      (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n),zero_mul,sub_nonpos] at this
    exact (J.center_mono (sup_le_sup (V.le_withLows low) le_rfl)).trans this
  apply ge_of_tendsto lim
  filter_upwards [Points.ready Q p (0+1),
    big.eventually (eventually_ge_atTop (u + 4*Module.finrank ℚ K + 13))] with t ready room
  have hg : 0 ≤ r t := by unfold r; have := Q.c_pos; positivity
  have sl : u - t.m*Q.c + (4*(Module.finrank ℚ K:ℝ)+13+r t) ≤ 0 := by
    unfold r at *
    linarith only [room]
  have fit : u = t.m*Q.c + (u - t.m*Q.c) := by ring
  have ok : Admissible Q t 0 V low y := by
    refine ⟨?_,fun j e => (height j e).mono ?_,?_⟩
    · constructor
      · exact fun e => e.elim
      · rw [Fintype.sum_empty];positivity
      · rw [Fintype.card_empty,Nat.cast_zero];positivity
      all_goals exact fun e => e.elim
    · simp only [Nat.cast_zero,zero_mul,add_zero]
      linarith only [sl,hg,Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K)]
    · exact fun t h => tag t.toCoreTest t.q_ne h.available
  simpa only [pow_one] using Width.below_joint (C:=0) (j:=1) ready
    (fit ▸ hu : 0 ≤ t.m*Q.c + (u - t.m*Q.c)) hg sl pf ok
    (fun j e => (height j e).mono fit.le) red f hf

#print axioms FreeTag.cheap
end OrbArithmetic.Envelope
