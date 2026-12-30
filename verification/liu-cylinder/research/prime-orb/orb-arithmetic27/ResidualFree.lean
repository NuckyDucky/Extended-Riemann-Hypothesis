import ResidualExtension

/-! ## Specialize the paid extension to the original low view

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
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

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable [Finite E] [Nonempty E] [Fintype ι] {D : Type} [Field D] {H : ColdPrice D}
  {i : K →+* D} {B R L : ℝ}

/-- The free extension specializes the priced statement, with the same loss. -/
theorem via_extension (red : IsReduction (H.global i) Q.res J) (low : LowOK V n a B R)
    (hn : 0 < n) [Finite T] [Nonempty T] (ans : E → T) (f : T → X)
    (hp : price f n - L ≤ jointGain (H.restrict i) J V a n (f ∘ ans)) :
    ∃ e, (Nat.card (Set.range f):ℝ) ≤
      factor n L * Nat.card (block (key (V.withLows a)) (f ∘ ans) e) := by
  simpa only [add_zero] using (free red low).count hn ans f hp

#print axioms via_extension
end OrbArithmetic.Residual
