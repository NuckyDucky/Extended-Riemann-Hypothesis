import OrbitPads
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem

/-!
# Digit circuits from signed orbit slots

The low-digit and seed interface, clock jobs and upgrade are those of OpenAI
math, Clock/Digit.lean, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The high-digit tensor uses OrbitPads.prepare.
-/
namespace FieldTarget.OrbitDigit
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo,seeds⟩ := pulse Q hq sa H J
  exact Clock.Upgrade.digit OrbitPads.bits (Clock.jobThm split) hq lo seeds

end FieldTarget.OrbitDigit

#print axioms FieldTarget.OrbitDigit.digit
