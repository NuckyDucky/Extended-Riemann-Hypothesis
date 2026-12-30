import SpanCore
import ChannelBinary

/-! ## Height as a parameter independent of the low signal budget

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Span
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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Channel
/-- The original LowOK budget and transfer test, with an independent height allowance.
Only the height field differs from Comparison/Gain. -/
structure Allowed (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) (x : ℝ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (s.m * Q.c + x)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (j : Fin n) (P : Momentum) (hP : P.s = 1) : A.Pass s.m (t.eval (y j)) P

variable [Fintype ι] {x z₀ : ℝ} {I : ℕ}

theorem compatible :
    Allowed Q s C (C * √(log s.m)) V a y ↔ Admissible Q s C V a y :=
  ⟨fun h => ⟨h.low,h.height,h.tag⟩,fun h => ⟨h.low,h.height,h.tag⟩⟩

theorem Allowed.mono (h : Allowed Q s C x V a y) (hx : x ≤ z₀) :
    Allowed Q s C z₀ V a y :=
  ⟨h.low,fun i e => (h.height i e).mono (add_le_add le_rfl hx),h.tag⟩

lemma exponent (s : Scale Q.q sa) (I : ℕ) (x : ℝ) :
    ∃ C : ℕ, I ≤ C ∧ x ≤ C * √(log s.m) := by
  have hl := sqrt_pos.mpr (log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge))
  obtain ⟨C,h⟩ := exists_nat_gt (x/√(log s.m))
  exact ⟨max I C,le_max_left ..,(div_le_iff₀ hl).mp
    (h.le.trans (Nat.cast_le.mpr (le_max_right ..)))⟩

theorem Allowed.increase (h : Allowed Q s I x V a y) (hi : I ≤ C)
    (hc : x ≤ C * √(log s.m)) : Admissible Q s C V a y :=
  ⟨h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hi),
   (h.mono hc).height,h.tag⟩

theorem Allowed.admissible (h : Allowed Q s I x V a y) : ∃ C, Admissible Q s C V a y := by
  obtain ⟨C,hi,hc⟩ := exponent (Q:=Q) s I x
  exact ⟨C,h.increase hi hc⟩

#print axioms compatible
#print axioms Allowed.mono
#print axioms exponent
#print axioms Allowed.increase
#print axioms Allowed.admissible
end OrbArithmetic.Span
