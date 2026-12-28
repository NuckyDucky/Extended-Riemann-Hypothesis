import ChannelStack

/-! ## Correcting the prefix carry at the original width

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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}

open Sectors (pass high_add)
def shift (Q : DigitPrime K) (m slots : ℕ) (b : Bool) : 𝓞 K :=
  AxisRadix.join Q (0 : ZMod (Q.q^m)) (if b then 1 else 0 : ZMod (Q.q^slots))

lemma high_shift (x : 𝓞 K) (b : Bool) : high Q m slots (x + shift Q m slots b) =
    high Q m slots x + (if b then 1 else 0) := by
  have h : high Q m slots (shift Q m slots b) = if b then 1 else 0 := by
    unfold high shift
    rw [AxisRadix.packed_read,Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _),
      Nat.div_eq_of_lt (ZMod.val_lt _),zero_add,ZMod.natCast_zmod_val]
  have no : pass Q m slots x (shift Q m slots b) = false := by
    unfold Sectors.pass shift
    rw [AxisRadix.packed_read,ZMod.val_zero,zero_add,Nat.mul_mod_right,add_zero]
    exact decide_eq_false (Nat.not_le.mpr (Nat.mod_lt _ (pow_pos Q.q_pos _)))
  rw [high_add,h,no]
  simp

abbrev Packet (Q : DigitPrime K) := Bool × WidthBox K (2 * Q.C + 2 * log 2)

def correction (Q : DigitPrime K) (m slots : ℕ) (p : Packet Q) :=
  shift Q m slots p.1 + Q.β (m+slots) * p.2.val

lemma normalize (x z : 𝓞 K) (hx : WidthLE x (limit slots Q m)) (hz : WidthLE z (limit slots Q m)) :
    ∃ (p : Packet Q) (out : 𝓞 K), WidthLE out (limit slots Q m) ∧
      high Q m slots out = high Q m slots x + high Q m slots z ∧
      out = x+z - correction Q m slots p := by
  let b := pass Q m slots x z
  let t := shift Q m slots b
  let out := Q.rep (m+slots) (Q.red (m+slots) (x+z-t))
  have ho : WidthLE out (limit slots Q m) := by
    rw [limit,← Nat.cast_add]
    exact Q.width_rep _ _
  have ht : WidthLE t (limit slots Q m) := AxisRadix.width Q _ _
  have red : Q.red (m+slots) out = Q.red (m+slots) (x+z-t) := Q.red_rep _ _
  let d := x+z-(t+out)
  have hd : Q.β (m+slots) ∣ d := by
    rw [← Q.red_eq_zero]
    unfold d
    rw [map_sub,map_add (Q.red _) t,red,map_sub]
    abel
  have box : WidthLE (Q.div (m+slots) d) (2*Q.C + 2*log 2) := by
    apply (Q.width_div _ ((hx.add hz).sub (ht.add ho))).mono
    rw [max_self,max_self,limit,Nat.cast_add]
    exact le_of_eq (by ring)
  refine ⟨(b,⟨Q.div (m+slots) d, box⟩),out,ho,?_,?_⟩
  · have h : high Q m slots out = high Q m slots (x+z-t) := by
      unfold high
      rw [red]
    rw [h]
    apply add_right_cancel (b := (if b then 1 else 0 : ZMod (Q.q^slots)))
    rw [←high_shift,show shift Q m slots b = t from rfl,sub_add_cancel,high_add]
  · change out = x+z-(t + Q.β (m+slots) * Q.div (m+slots) d)
    rw [Q.mul_div hd]
    unfold d
    abel

#print axioms high_shift
#print axioms normalize
end OrbArithmetic.Channel
