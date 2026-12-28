import WingFlex

/-! ## Moving an arithmetic digit above the original ceiling

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

variable {i j : ℕ}

/-- If an integer vanishes at i+1, its multiple by βⱼ/βᵢ vanishes at j+1. -/
lemma move_zero (Q : DigitPrime K) (h : i ≤ j) {x : 𝓞 K} (hx : Q.red (i+1) x = 0) :
    Q.red (j+1) (Q.quot j i * x) = 0 := by
  have h₀ : Q.red i x = 0 := by rw [← Q.trunc_red (Nat.le_succ i),hx,map_zero]
  obtain ⟨y,rfl⟩ := Q.red_eq_zero.mp h₀
  rw [← mul_assoc, Q.quot_mul h, Q.red_β_mul_eq_zero]
  exact Q.red_β_mul_eq_zero.mp hx

lemma move_eq (Q : DigitPrime K) (h : i ≤ j) {x y : 𝓞 K}
    (e : Q.red (i+1) x = Q.red (i+1) y) :
    Q.red (j+1) (Q.quot j i * x) = Q.red (j+1) (Q.quot j i * y) := by
  rw [← sub_eq_zero,← map_sub,← mul_sub]
  exact move_zero Q h (by rw [map_sub,e,sub_self])

def move (Q : DigitPrime K) (h : i ≤ j) : ZMod (Q.q^(i+1)) →+ ZMod (Q.q^(j+1)) where
  toFun x := Q.red (j+1) (Q.quot j i * Q.rep (i+1) x)
  map_zero' := move_zero Q h (Q.red_rep _ _)
  map_add' x y := by
    rw [← map_add,← mul_add]
    exact move_eq Q h (by rw [Q.red_rep,map_add,Q.red_rep,Q.red_rep])

@[simp] lemma move_red (Q : DigitPrime K) (h : i ≤ j) (x : 𝓞 K) :
    move Q h (Q.red (i+1) x) = Q.red (j+1) (Q.quot j i*x) :=
  move_eq Q h (Q.red_rep _ _)

/-- Projection of the original peel to exactly the new position. -/
lemma peel [ReadKnowledge] {E : Type} [Finite E] {V : View Plane E}
    {F : Profile} {x o : E → 𝓞 K} (hi : i < s.N) (h : i ≤ j)
    (hp : V.Knows Q.q (fun t => Q.red s.N (x t - Q.β i * o t)) F) :
    V.Knows Q.q (fun t => Q.red (j+1) (Q.quot j i * x t - Q.β j * o t)) F := by
  apply ((hp.map (Q.trunc (show i+1 ≤ s.N from hi)).toAddMonoidHom).map (move Q h)).congr
  intro t
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    Q.trunc_red,move_red,mul_sub,← mul_assoc,Q.quot_mul h]

#print axioms move_zero
#print axioms move_red
#print axioms peel
end OrbArithmetic.Tower
