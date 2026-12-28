import ChannelFrame
import Batteries.Tactic.OpenPrivate

/-! ## Make the overlap small at the extended depth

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

open OrbArithmetic.Channel (overlap)
open OrbArithmetic.Half (Frame)
open private Channel.frame Channel.wide Channel.width_upper Channel.width_lower from ChannelFrame
variable {q : ℕ}

theorem narrow_frame (s : Scale q sa) (Δ : ℕ) : ∃ r, Frame s r ∧ overlap r ≤ ((s.N+Δ:ℕ):ℝ)⁻¹ := by
  let L := max 1 (max (((s.m:ℝ)^100)^120) (8 * ((s.N+Δ:ℕ):ℝ)))
  have hL : 1 ≤ L := le_max_left ..
  have hN : 8 * ((s.N+Δ:ℕ):ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Channel.frame L,Channel.wide hL ((le_max_left _ _).trans (le_max_right _ _)) ?_,?_⟩
  · exact le_trans (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) Δ]) hN
  have hn : 0 < ((s.N+Δ:ℕ):ℝ) := by exact_mod_cast (s.m_pos.trans_le s.m_le_N).trans_le (Nat.le_add_right _ Δ)
  have h : 8/L ≤ ((s.N+Δ:ℕ):ℝ)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by linarith only [hL] : 0 < L) hn,one_mul]
    exact hN
  unfold overlap
  linear_combination 2 * Channel.width_upper hL + Channel.width_lower L + h

#print axioms narrow_frame
end OrbArithmetic.Tower
