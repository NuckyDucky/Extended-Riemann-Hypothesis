import WidthMarket
import WidthBlock

/-! ## Seventy-four bits in the 277 price for a full 81-bit block

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders
open OrbArithmetic.Points
open Signed Activation Activation.Extraction
attribute [local instance] readKnowledge

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {E ι X : Type} [Finite E] [Fintype ι]
  {n slots bits C : ℕ} [NeZero n] {loss : ℝ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

theorem Full.signed (h : Full Q s G J C slots bits loss n V a y)
    {d : ℕ} (e : Packing d bits) (t : Choices d bits n) :
    ∃ r : ReadFrame, r.Good ∧
    rate r * floorBits d bits * log 2 - loss ≤ seen Q s.m slots bits G J V a y (first P R e t) := by
  obtain ⟨r,hr,all⟩ := h.all
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine ⟨r,hr,le_trans ?_ (all (first P R e t))⟩
  rw [le_sub_comm,div_le_iff₀ hn]
  unfold debt
  change (rate r + width r.anchors) * (n * (bits * log 2)) -
    J.center (board r.anchors (first P R e t)) ≤ _
  linear_combination initial J.toPrice P R r hr e t

theorem Full.first81 (h : Full Q s G J C slots bits loss n V a y)
    (e : Packing 3 bits) (t : Choices 3 bits n) :
    Radix.slope * (74 * (↑(bits/81 : ℕ):ℝ) + ↑(bits%81 : ℕ)) * log 2 - loss ≤
      seen Q s.m slots bits G J V a y (first P R e t) := by
  obtain ⟨r,hr,lower⟩ := h.signed P R e t
  rw [seventy_four, mul_comm (↑(bits/81 : ℕ):ℝ) 74] at lower
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rate_lower hr) (by positivity))
    (log_nonneg (by norm_num))) le_rfl) lower

theorem Full.fraction (h : Full Q s G J C slots bits loss n V a y)
    (e : Packing 3 bits) (t : Choices 3 bits n) :
    Radix.slope * (74/81 * bits) * log 2 - loss ≤
      seen Q s.m slots bits G J V a y (first P R e t) := by
  obtain ⟨r,hr,lower⟩ := h.signed P R e t
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul (rate_lower hr) (floor_fraction bits) (by positivity)
      (slope_pos.le.trans (rate_lower hr)))
    (log_nonneg (by norm_num))) le_rfl) lower

#print axioms Full.signed
#print axioms Full.first81
#print axioms Full.fraction
end OrbArithmetic.Spectrum
