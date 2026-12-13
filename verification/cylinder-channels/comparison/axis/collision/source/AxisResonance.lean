import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
import AxisReflection
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

import OrbitJob

/-!
# The pulse and clock stages with the same signed scalar gates

Composition through the pulse interfaces adapted from OpenAI math,
Resonance/Pulse, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. All fan instances here use the project's arithmetic split.
-/
namespace FieldTarget.AxisResonance
open NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Resonance Reflection.Mirror Primes

theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct AxisReflection.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed AxisReflection.splitting⟩

theorem digit {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  have reads : FiniteRead := finiteRead
  exact OrbitJob.digit AxisReflection.splitting pulse Q hq sa H J

end FieldTarget.AxisResonance

#print axioms FieldTarget.AxisResonance.pulse
#print axioms FieldTarget.AxisResonance.digit
