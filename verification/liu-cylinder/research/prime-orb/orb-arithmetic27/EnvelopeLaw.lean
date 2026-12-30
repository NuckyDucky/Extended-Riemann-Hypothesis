import EnvelopeLimit

/-! ## An absolute ceiling at fixed scale for every output height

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

open OrbArithmetic.Channel (saving)
variable [Fintype ι] {x ℓ : ℝ}

def constant (K : Type) [Field K] [NumberField K] := 3*(Module.finrank ℚ K:ℝ)*log 3/8

lemma constant_pos (K : Type) [Field K] [NumberField K] : 0 < constant K := by
  have h := log_pos (by norm_num : (1:ℝ) < 3)
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  unfold constant
  positivity

theorem budget (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (hl : ℓ ∈ s.core.carrier)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f + saving a / n ≤
      constant K * ℓ * ((∑ j, (a j).budget) / n) := by
  have pos := s.core.pos_of_mem hl
  refine (hidden_bound pf red adm hl f hf).trans ?_
  calc
    _ ≤ 3*ℓ/8 * (∑ j, Module.finrank ℚ K * log 3 * (a j).budget) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        fun _ _ => weighted_le _) (by positivity)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum,constant];ring

theorem cap (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (hl : ℓ ∈ s.core.carrier)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f ≤
      constant K * ℓ * ((s.m:ℝ)^2 * (s.b:ℝ)^50) := by
  refine (le_add_of_nonneg_right
    (div_nonneg (Channel.saving_nonneg a) (Nat.cast_nonneg n))).trans
      ((budget pf red adm hl f hf).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (constant_pos K) (s.core.pos_of_mem hl)).le
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ)<n),mul_comm _ (n:ℝ)]
  exact adm.low.budget

/-- At a single fixed scale and for any output height or polynomial size exponent. -/
theorem fixed (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) :
    gain (H.restrict i) J V a y ≤ constant K * ((s.m:ℝ)^2 * (s.b:ℝ)^51) := by
  obtain ⟨ℓ,hl⟩ := frequency s
  have h := cap pf red adm hl (fun e j => y j e) (fun _ _ e => funext e)
  have hmax := (s.regL.subset (s.regL.core_subset hl)).2
  refine h.trans ?_
  rw [pow_succ (s.b:ℝ) 50]
  have hc := constant_pos K
  linear_combination constant K * (s.m:ℝ)^2 * (s.b:ℝ)^50 * hmax

#print axioms budget
#print axioms cap
#print axioms fixed
end OrbArithmetic.Envelope
