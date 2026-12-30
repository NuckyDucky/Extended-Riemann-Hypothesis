import TowerRun

/-! ## The angular budget suffices for both the final credit and the original size bounds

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

variable {I C Δ : ℕ}
open Resonance.Spread

def Paid (Q : DigitPrime K) (s : Scale Q.q sa) (Δ : ℕ) :=
  mass Q s Δ ≤ (s.m:ℝ)^2 * (s.b:ℝ)^50 / 2

lemma unit_eq (Q : DigitPrime K) (s : Scale Q.q sa) :
    unitCost Q s = 2*(1+Initial.height Q)*s.m/first s := by
  rw [unitCost,div_div_eq_mul_div]
  ring

lemma unit_lower (Q : DigitPrime K) (s : Scale Q.q sa) :
    (s.b:ℝ)^50 ≤ unitCost Q s := by
  have he : (s.b:ℝ)^51 ≤ s.m := by
    rw [s.m_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast s.b_pos) (by have := sa.J_large;omega)
  rw [unit_eq,le_div_iff₀ (pos s)]
  calc
    _ ≤ (s.b:ℝ)^50 * s.b := mul_le_mul_of_nonneg_left (bounds s).2 (by positivity)
    _ = (s.b:ℝ)^51 := by ring
    _ ≤ s.m := he
    _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith only [Initial.height_pos Q])

lemma Paid.square (h : Paid Q s Δ) : Δ ≤ s.m^2 := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hu : (Δ:ℝ) * (s.b:ℝ)^50 ≤ mass Q s Δ :=
    (mul_le_mul_of_nonneg_left (unit_lower Q s) (Nat.cast_nonneg Δ)).trans
      (le_add_of_nonneg_left (by unfold standard;positivity))
  have h' : (Δ:ℝ) ≤ (s.m:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (s.b:ℝ)^50)
    exact hu.trans (h.trans (half_le_self (by positivity)))
  exact_mod_cast h'

lemma Paid.size_cap (h : Paid Q s Δ) (hc : I+4 ≤ C) :
    ((s.N+Δ:ℕ):ℝ)*(s.m:ℝ)^I ≤ (s.m:ℝ)^C/2 := by
  have hm : 2 ≤ (s.m:ℝ) := by exact_mod_cast s.m_ge
  have he : (s.b:ℝ)^2 ≤ s.m := by
    rw [s.m_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast s.b_pos) (by have := sa.J_large;omega)
  have hn : (s.N:ℝ) ≤ (s.m:ℝ)^2 := by
    rw [Scale.N,Nat.cast_mul,Nat.cast_pow, pow_two (s.m:ℝ)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have ht : ((s.N+Δ:ℕ):ℝ) ≤ (s.m:ℝ)^3 := by
    rw [Nat.cast_add,pow_succ]
    nlinarith only [hn,show (Δ:ℝ) ≤ (s.m:ℝ)^2 by exact_mod_cast h.square,
      mul_le_mul_of_nonneg_left hm (sq_nonneg (s.m:ℝ))]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (s.m:ℝ)^3 * (s.m:ℝ)^I * s.m := by gcongr
    _ = (s.m:ℝ)^(I+4) := by rw [pow_add];ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hc

#print axioms unit_eq
#print axioms unit_lower
#print axioms Paid.square
#print axioms Paid.size_cap
end OrbArithmetic.Tower
