import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading closed bands in log coordinates

This construction uses the public Mesh and Band interfaces of OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.OrbitBands
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

def Reads {B : ℝ} {N : ℕ} (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x : ℝ, x ∈ L.carrier ↔ 0 < x ∧
    ∃ i, g.left i (a i) + r ≤ Real.log x ∧ Real.log x ≤ g.right i (a i) - r

end FieldTarget.OrbitBands
#print axioms FieldTarget.OrbitBands.Reads
