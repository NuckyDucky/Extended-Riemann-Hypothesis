import ResidualGroup
import ResidualCells

/-! ## Exactly when seventeen trits per block and one shared trit suffice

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

open OrbArithmetic.Cylinders (missed)

theorem group_add (s t : ℕ) : groupSize (s+t) = groupSize s * groupSize t := by
  rw [groupSize,groupSize,groupSize,mul_add,pow_add]

theorem last (r : ℕ) : groupSize r ≤ 3^(17*r+1) ↔ r ≤ 28 := by
  have mult (s : ℕ) : 3^(17*s) ≤ groupSize s := by
    rw [groupSize,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left packet.1.le s
  constructor
  · intro he
    by_contra! big
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 29 ≤ r by omega)
    rw [group_add,show 17*(29+t)+1=494+17*t by omega,pow_add] at he
    exact (not_lt_of_ge he) ((mul_lt_mul_of_pos_right packet.2.2.2.2
      (by positivity : (0:ℕ) < 3^(17*t))).trans_le (Nat.mul_le_mul_left _ (mult t)))
  · intro h
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    have a := packet.2.2.2.1
    rw [ht,group_add] at a
    have b : groupSize r * 3^(17*t) ≤ 3^(17*r+1) * 3^(17*t) :=
      calc
        _ ≤ _ := Nat.mul_le_mul_left _ (mult t)
        _ ≤ _ := a
        _ = _ := by rw [← pow_add, show 17*r+1+17*t=477 by omega]
    exact le_of_mul_le_mul_right b (by positivity)

variable {M b : ℕ}

theorem immediate (hm : 0 < M) (hH : groupSize b ≤ M) (r n : ℕ) :
    (units (M^(r*n)) (2^(missed 3 (81*(b*r))*n))) = 1 := by
  rw [grouped]
  exact units_small (pow_pos hm _) (by unfold groupSize; positivity) (Nat.pow_le_pow_left hH _)

#print axioms group_add
#print axioms last
#print axioms immediate
end OrbArithmetic.Residual
