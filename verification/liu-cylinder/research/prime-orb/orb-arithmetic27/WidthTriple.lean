import WidthMean

/-! ## Uniform signed triples and the price they retain

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbDelay OrbDelay.SignCount

private lemma card_bound {X : Type} {i : Fintype X} {n : ℕ}
    (h : @Fintype.card X i ≤ n) : Nat.card X ≤ n :=
  (@Nat.card_eq_fintype_card X i).trans_le h

private lemma card_eq {X : Type} {i : Fintype X} {n : ℕ}
    (h : @Fintype.card X i = n) : Nat.card X = n :=
  (@Nat.card_eq_fintype_card X i).trans h

def letter (z : Bool) (x : Bits) : Reps z := ⟨canon z x, idem z x⟩

lemma onto (z : Bool) : Function.Surjective (letter z) :=
  fun i => ⟨i.val, Subtype.ext i.property⟩

def count (z : Bool) (i : Reps z) := Fintype.card {y // letter z y = i}

set_option maxHeartbeats 6000000 in
theorem distribution : ∀ z : Bool,
    (∑ i, count z i) = 8 ∧
    (∀ i, count z i = 1 ∨ count z i = 2) := by
  intro z
  constructor
  · unfold count
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (letter z))]
    decide +kernel
  · intro i
    have h : count z i = Fintype.card (Pair z i.val) := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      rw [Subtype.ext_iff]
      change canon z x = i.val ↔ canon z i.val = canon z x
      rw [i.property,eq_comm]
    obtain ⟨y,hy⟩ := onto z i
    have : Nonempty {y // letter z y = i} := ⟨y,hy⟩
    have hp : 0 < count z i := Fintype.card_pos
    have hl : count z i ≤ 2 := by
      rw [h, ← Nat.card_eq_fintype_card]
      exact card_bound (numPair z i.val)
    clear h
    omega

lemma counted (z : Bool) (i : Reps z) :
    Nat.card (Piece (letter z) i) = count z i := by
  unfold Piece count
  exact Nat.card_eq_fintype_card

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (J : PlanePrice v) (a : Finset Plane)

/-- The mean ambiguity in a uniform triple is a half or a quarter of a bit. -/
theorem triple_price (hb : 0 < wide a) (z : Bool) :
    width a * (3 * log 2) + (wide a - width a) * (3 - if z then 1/2 else 1/4) * log 2 ≤
      J.center (board a (letter z)) := by
  obtain ⟨mass,sizes⟩ := distribution z
  have hm : ∑ i, (Nat.card (Piece (letter z) i):ℝ) = 8 := by
    simp only [counted]
    exact_mod_cast mass
  have he : ∑ i, (Nat.card (Piece (letter z) i):ℝ) * log (Nat.card (Piece (letter z) i)) =
      8 * ((if z then 1/2 else 1/4) * log 2) := by
    simp only [counted]
    calc
      _ = ∑ i, ((count z i:ℝ) - 1) * (2 * log 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases sizes i with h|h <;> norm_num [h]
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum, mass, Finset.sum_const,
          Finset.card_univ, ← Nat.card_eq_fintype_card, card_eq (numReps z)]
        cases z <;> norm_num <;> ring
  have h := mean_price J a hb (letter z) (onto z) (by norm_num) hm he
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow] at h
  push_cast at h
  exact le_trans (le_of_eq (by ring)) h

#print axioms distribution
#print axioms triple_price
end OrbArithmetic.Spectrum
