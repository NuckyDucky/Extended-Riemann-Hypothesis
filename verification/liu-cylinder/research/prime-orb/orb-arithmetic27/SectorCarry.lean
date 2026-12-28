import SectorCover
import WidthObservation

/-! ## Only one carry across a high block

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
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
variable {m slots : ℕ} {p : Plan} {D D' : Cell} {r t : ReadFrame}

def high (Q : DigitPrime K) (m slots : ℕ) (x : 𝓞 K) : ZMod (Q.q^slots) :=
  ((Q.red (m+slots) x).val / Q.q ^ m : ℕ)

def pass (Q : DigitPrime K) (m slots : ℕ) (x y : 𝓞 K) : Bool :=
  decide (Q.q^m ≤ (Q.red (m+slots) x).val % (Q.q^m) + (Q.red (m+slots) y).val % (Q.q^m))

lemma high_val (x : 𝓞 K) :
    (high Q m slots x).val = (Q.red (m+slots) x).val / Q.q^m := by
  apply ZMod.val_natCast_of_lt
  apply Nat.div_lt_of_lt_mul
  simpa only [pow_add] using (Q.red (m+slots) x).val_lt

lemma high_add (x z : 𝓞 K) :
    high Q m slots (x+z) = high Q m slots x + high Q m slots z +
      (if pass Q m slots x z then 1 else 0) := by
  have hpos : 0 < Q.q^m := pow_pos Q.prime_q.pos m
  unfold high pass
  rw [map_add,ZMod.val_add]
  conv => lhs; arg 1; arg 1; arg 2; rw [pow_add]
  rw [Nat.mod_mul_right_div_self,ZMod.natCast_mod,Nat.add_div hpos]
  simp only [Nat.cast_add, decide_eq_true_eq, apply_ite Nat.cast, Nat.cast_one,Nat.cast_zero]

lemma code_of_high {x z : 𝓞 K} (h : high Q m slots x = high Q m slots z) :
    Radix.decode p slots Q m x = Radix.decode p slots Q m z := by
  have a := congrArg ZMod.val h
  rw [high_val, high_val] at a
  unfold Radix.decode
  rw [a]

lemma add_known {x z : E → 𝓞 K}
    (hs : V.center.Holds finalSite (fun e => high Q m slots (x e + z e)))
    (hc : V.center.Holds finalSite (fun e => pass Q m slots (x e) (z e))) :
    V.Knows Q.q ((high Q m slots ∘ x) + (high Q m slots ∘ z)) depth := by
  apply View.Knows.of_holds_single
  apply (hs.map₂ hc fun u b => u - (if b then 1 else 0)).congr
  intro e
  simp only [high_add,add_sub_cancel_right,Pi.add_apply,Function.comp_apply]

#print axioms high_val
#print axioms high_add
#print axioms code_of_high
#print axioms add_known
end OrbArithmetic.Sectors
