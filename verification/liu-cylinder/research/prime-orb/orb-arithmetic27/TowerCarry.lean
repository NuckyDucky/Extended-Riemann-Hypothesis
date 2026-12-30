import TowerRun
import WingSide

/-! ## Bounded carry and payout at a new terminal position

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

open FieldTarget.AxisLedger (carryOverhead)
attribute [local instance] readKnowledge
variable (U : Plan) {T : ℕ} {E : Type} {n : ℕ}

abbrev Extended (Q : DigitPrime K) (T : ℕ) (w : Fin n → E → 𝓞 K) :=
  Shares (Fin 3) (residue Q T w)

variable {w : Fin n → E → 𝓞 K}

def liftPart (i : Fin n) (j : Fin 3) (z : Extended Q T w) : 𝓞 K :=
  Q.rep T (z.part j i)

def Decomposition (c : Extended Q T w → Fin n → Box U Q) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β T * (c z i).val

/-- A carry fits in the box and completes the residue read
into an integer decomposition. -/
theorem exists_carry (hw : ∀ i t, WidthLE (w i t) (T*Q.c + U.slack + 2)) :
    ∃ c : Extended Q T w → Fin n → Box U Q, Decomposition U c := by
  suffices hc : ∀ (z : Extended Q T w) (i), ∃ b : Box U Q,
      w i z.base = (∑ j, liftPart i j z) + Q.β T * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β T ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (T * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div T x) (U.slack + carryOverhead Q) := by
    refine AxisRadix.close_bound Q T U.nonneg ?_ hu
    exact hw i z.base
  refine ⟨⟨Q.div T x, ht⟩, ?_⟩
  change _ = _ + Q.β T * Q.div T x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm
def carryView (V : View Plane E) (f : Fin 3 → Finset Plane)
    (c : Extended Q T w → Fin n → Box U Q) : View Plane (Extended Q T w) :=
  V.read (residue Q T w) f ⊔ View.copy axis c

def shift (Q : DigitPrime K) {M : ℝ} (hm : 0 ≤ M) : Plan :=
  fixed 0 (M + 2*Q.C + 1) (by have := Q.C_pos; positivity)

def error (Q : DigitPrime K) {M : ℝ} (hm : 0 ≤ M) (D : ℕ) :=
  err (shift Q hm) Q D + penalty Q D

lemma payout {M : ℝ} {hm : 0 ≤ M} {D Δ : ℕ} {r : ReadFrame} (hr : Half.Frame s r)
    (hΔ : Δ ≤ s.m^2) :
    -error Q hm D + fee (shift Q hm) Q + ((s.N+Δ:ℕ):ℝ) * log Q.q * r.F.mass ≤
      quota Q D (s.N+Δ) (2+Δ * delta s s.m) := by
  have hq := log_q_pos Q
  have hu := (shift Q hm).nonneg
  have hc : fee (shift Q hm) Q ≤ Module.finrank ℚ K * ((shift Q hm).slack + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (add_nonneg hu (AxisRadix.allowance_nonneg Q _))
  unfold error err quota
  have e := mul_le_mul_of_nonneg_right (end_bound hΔ) (penalty_nonneg Q D)
  linear_combination ((s.N+Δ:ℕ):ℝ) * log Q.q * hr.upper + hc + e

#print axioms exists_carry
#print axioms payout
end OrbArithmetic.Tower
