import OrbJoint
import OrbitLow
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Restriction

/-! ## Low signals have no positive net price

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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

open Activation.LowSensors
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  [Finite E] [Nonempty E] [Fintype ι] {M B : ℝ}
attribute [local instance] Mask.law Sensors.law

/-- The auxiliary resolution is independent of the fixed data. -/
theorem low_price {P : Pricing (𝓞 K) A} (red : IsReduction P Q.res J)
    (low : LowOK V n a M B) :
    J.center (V.withLows a) ≤ P.price.center V + charge a := by
  have lim : Tendsto (fun b : ℝ => P.price.center V + charge a + n/b) atTop
      (𝓝 (P.price.center V + charge a)) := by
    simpa using (tendsto_const_nhds (x:=(n:ℝ)) |>.div_atTop tendsto_id).const_add
      (P.price.center V + charge a)
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop B,
    Resolution.eventually_tuned (log Q.q) 2] with b hb hB ht
  obtain ⟨r,hr⟩ := ht
  have h := OrbitLow.cost (C:=1) (k:=1) hb hr (low.mono le_rfl (by rwa [pow_one])) P
  rw [pow_one] at h
  exact (lows_le red V a (r.sensors a)
    (fun j => (r.reaches a j).covers (pow_pos r.pos 2).le)).trans h

theorem base (red : IsReduction (H.global i) Q.res J) (low : LowOK V n a M B) :
    J.center (V.withLows a) ≤ (H.restrict i).center V + charge a := by
  rw [ColdPrice.restrict_center]
  exact low_price red low

#print axioms low_price
#print axioms base
end OrbArithmetic.Channel
