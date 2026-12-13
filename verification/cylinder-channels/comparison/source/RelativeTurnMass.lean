import RelativeMass
import FrobeniusTurns
import TurnBalance
import SignedPrimePairTower

/-!
# The exact turn reading at a rational prime

All places of one arithmetic Frobenius element together carry half the
turn indicator. The other half belongs to the inverse element.
-/

namespace FieldTarget.PrimePairs.TurnReading
open NumberField MinimalCompositum PrimeHorn CylinderBand
open RelativeSelector FrobeniusTurns
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
local notation "frobMass" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass

theorem good {p : ℕ} (hp : p.Prime) (h23 : 23 < p) :
    relativeGoodPrime CommutatorField Upper p := by
  apply relativeGoodPrime_of_mem_cell_of_ge_46 (m := p+23) (by omega) _ hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩

noncomputable def bit (P : PlaceChoices) (p : ℕ) : ℝ :=
  if p % 12 = 1 ∧ kindAt P p = .turn then 1 else 0

theorem bit_split (P : PlaceChoices) {p : ℕ} (hp : p.Prime) (h23 : 23 < p) :
    bit P p =
      (if rationalPrimeSplitsCompletely CommutatorField p then (1 : ℝ) else 0) -
      (if rationalPrimeSplitsCompletely Upper p then (1 : ℝ) else 0) := by
  have hg := good hp h23
  by_cases hm : p % 12 = 1
  · have h : weight CommutatorField Upper p =
        8 * signedPrimeCoefficient P p * Real.log p :=
      (weight_eq_good _ _ hg).trans (relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient P hp hm)
    have hd : Module.finrank ℚ CommutatorField = 8 :=
      commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
    rw [weight, degreeMark, degreeMark, hd, upper_finrank] at h
    have hc := mul_right_cancel₀ (Real.log_pos (show 1 < (p : ℝ) from by
      exact_mod_cast hp.one_lt)).ne' h
    by_cases hU : rationalPrimeSplitsCompletely Upper p
    · have hL := rationalPrimeSplitsCompletely_of_tower CommutatorField Upper hp hg.2.1 hg.2.2 hU
      norm_num [hL,hU] at hc
      have h0 : signedPrimeCoefficient P p = -2 := by linarith
      norm_num [bit,kindAt,hm,hL,hU,h0]
    · by_cases hL : rationalPrimeSplitsCompletely CommutatorField p
      · norm_num [hL,hU] at hc
        have h1 : signedPrimeCoefficient P p = 1 := by linarith
        norm_num [bit,kindAt,hm,hL,hU,h1]
      · norm_num [hL,hU] at hc
        have h0 : signedPrimeCoefficient P p = 0 := by linarith
        norm_num [bit,kindAt,hm,hL,hU,h0]
  · obtain ⟨hL,hU⟩ := nonsplit_off_mod_twelve hg hm
    simp [bit, hm, hL, hU]

theorem bit_eq_twice_mass (P : PlaceChoices) (g : Turn) (p : Nat.Primes)
    (h23 : 23 < p.val) : bit P p.val = 2 * frobMass g.val p := by
  let := Fintype.ofFinite Gal(Upper/ℚ)
  let : Fintype Turn := Fintype.ofFinite Turn
  have h := good p.property h23
  rw [bit_split P p.property h23, ← layer_mass lowerInclusion p h.2.1 h.2.2,
    turn_sum g (fun j => frobMass j p), turn_mass_inv g p, two_mul]

theorem prime_eq (P : PlaceChoices) (g : Turn) (p : Nat.Primes) (h23 : 23 < p.val) :
    primeWeight g.val p = bit P p.val * dLog p / 2 := by
  rw [bit_eq_twice_mass P g p h23, primeWeight]
  ring

end FieldTarget.PrimePairs.TurnReading

#print axioms FieldTarget.PrimePairs.TurnReading.good
#print axioms FieldTarget.PrimePairs.TurnReading.bit_split
#print axioms FieldTarget.PrimePairs.TurnReading.bit_eq_twice_mass
#print axioms FieldTarget.PrimePairs.TurnReading.prime_eq
