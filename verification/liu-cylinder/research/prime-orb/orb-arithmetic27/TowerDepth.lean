import TowerBudget

/-! ## The exact number of added digits paid for by the unused half budget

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

open Resonance.Spread
variable {Δ : ℕ}

def extra (Q : DigitPrime K) (s : Scale Q.q sa) : ℕ :=
  ⌊((s.m:ℝ)^2*s.b^50/2 - s.N*standard s) / unitCost Q s⌋₊

theorem paid_iff : Paid Q s Δ ↔ Δ ≤ extra Q s := by
  have hu : 0 < unitCost Q s := by
    have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
    exact lt_of_lt_of_le (by positivity) (unit_lower Q s)
  have avail : 0 ≤ (s.m:ℝ)^2*(s.b:ℝ)^50/2 - s.N*standard s :=
    sub_nonneg.mpr (Sectors.half_budget s (I:=0) (C:=4) le_rfl).1
  rw [extra,Nat.le_floor_iff (div_nonneg avail hu.le),le_div_iff₀ hu,
    le_sub_iff_add_le',Paid,mass]

theorem paid (Q : DigitPrime K) (s : Scale Q.q sa) : Paid Q s (extra Q s) :=
  paid_iff.mpr le_rfl

theorem extra_eq (Q : DigitPrime K) (s : Scale Q.q sa) :
    extra Q s = ⌊((s.m:ℝ)*(s.b^50-2*(s.b:ℝ)^12)*first s)/(4*(1+Initial.height Q))⌋₊ := by
  have hp := pos s
  have hh := Initial.height_pos Q
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  unfold extra standard
  rw [unit_eq, Scale.N, Nat.cast_mul, Nat.cast_pow]
  congr 1
  field_simp
  ring

theorem extra_lower (Q : DigitPrime K) (s : Scale Q.q sa) :
    ⌊(s.m:ℝ)*(s.b:ℝ)^49/(8*(1+Initial.height Q))⌋₊ ≤
       ⌊(s.m:ℝ)*(s.b:ℝ)^50 * first s/(8*(1+Initial.height Q))⌋₊ ∧
    ⌊(s.m:ℝ)*(s.b:ℝ)^50 * first s/(8*(1+Initial.height Q))⌋₊ ≤ extra Q s := by
  have hb : 2 ≤ (s.b:ℝ) := by exact_mod_cast s.b_ge
  have h₁ : 1 ≤ (s.b:ℝ) := by linarith
  have hp := pos s
  have hh := Initial.height_pos Q
  have hsmall : 4 * (s.b:ℝ)^12 ≤ (s.b:ℝ)^50 := by
    calc
      _ ≤ (s.b:ℝ)^2 * (s.b:ℝ)^12 := by gcongr; nlinarith
      _ ≤ _ := by rw [← pow_add];gcongr;norm_num
  rw [extra_eq]
  constructor
  · apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ = (s.m:ℝ)*(s.b:ℝ)^50 * (1/(s.b:ℝ)) := by field_simp
      _ ≤ _ := by gcongr; exact (bounds s).1
  · apply Nat.floor_mono
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination 4 * (s.m:ℝ) * first s * (1 + Initial.height Q) * hsmall

#print axioms paid_iff
#print axioms paid
#print axioms extra_eq
#print axioms extra_lower
end OrbArithmetic.Tower
