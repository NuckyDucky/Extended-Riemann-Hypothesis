import DeterminantScale
import PaintedDetCap

/-! # One precision for all painted turn witnesses at a scale

The choice of precision depends only on b and m. For every admissible
dilation the painted matrix gives the same exponents as the arithmetic
Frobenius count for either of the two nonidentity turns.
-/

namespace FieldTarget.PrimePairs.TurnReading

open Filter MinimalCompositum PrimeHorn CylinderBand CylinderBand.Twelve
open RelativeSelector CylinderDet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

noncomputable section

variable {q : ℕ} {A : ScaleParams}

def exactN (s : Scale q A) : ℕ := precision Upper (scaleModulus s)

theorem exactN_pos (s : Scale q A) : 0 < exactN s :=
  precision_pos Upper (scaleModulus_pos s)

theorem density_factor (P : PlaceChoices) (g : Turn) (p : Nat.Primes) (h23 : 23 < p.val) :
    density P p = localFactor g.val p := by
  have h : matrixTurn P p.val = bit P p.val := matrixTurn_eq P p.property h23
  rw [density, h, bit_eq_twice_mass P g p h23, localFactor]
  ring

theorem exact_rounding (P : PlaceChoices) (g : Turn) (s : Scale q A)
    {t : ℝ} (ht : t ∈ s.H.carrier) (p : Nat.Primes) (hp : p ∈ sample s t) :
    low (density P) (exactN s) p = CylinderDet.count (scaleModulus s) g.val p ∧
    high (density P) (exactN s) p = CylinderDet.count (scaleModulus s) g.val p := by
  rw [low, high, density_factor P g p (core_good s ht hp)]
  exact no_rounding g.val p (scaleModulus_dvd s ht p hp)

theorem exact_cost (P : PlaceChoices) (s : Scale q A) {t : ℝ} (ht : t ∈ s.H.carrier) :
    bill (sample s t) (high (density P) (exactN s)) =
      exactN s * s.core.weight (t / s.X) (readWeight P) := by
  let g := turn_nonempty.some
  have he : bill (sample s t) (high (density P) (exactN s)) =
      bill (sample s t) (CylinderDet.count (scaleModulus s) g.val) := by
    rw [bill_eq, bill_eq]
    exact Finset.sum_congr rfl fun p hp => by rw [(exact_rounding P g s ht p hp).2]
  rw [he, sample, exact_bill _ g.val (scaleModulus_dvd s ht), localFactor_total, band_eq P g s ht]
  rfl

theorem exact_finite_iff (P : PlaceChoices) (s : Scale q A) {t : ℝ} (ht : t ∈ s.H.carrier) :
    Witness (density P) s t (exactN s) ↔ ∃ n, Witness (density P) s t n := by
  rw [finite_iff P s t, Witness, exact_cost P s ht,
    mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr (exactN_pos s)), and_iff_right (exactN_pos s)]

theorem exact_obstruction (P : PlaceChoices) (s : Scale q A) (g : Turn) :
    s.Excess g.val⁻¹ ↔ ∀ t ∈ s.H.carrier, ¬ Witness (density P) s t (exactN s) := by
  rw [obstruction P s g]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [exact_finite_iff P s ht, not_exists]

theorem exact_det_iff (P : PlaceChoices) (q : ℕ) :
    (∀ A : ScaleParams, ∀ᶠ s in Scale.large q A, ∃ t ∈ s.H.carrier,
      Witness (density P) s t (exactN s)) ↔ RelativeGrid.Cap lowerInclusion q := by
  rw [← det_iff P q, DetCap]
  refine forall_congr' fun A => eventually_congr ?_
  filter_upwards with s
  exact exists_congr fun _ => and_congr_right fun ht => exact_finite_iff P s ht

end
end FieldTarget.PrimePairs.TurnReading

#print axioms FieldTarget.PrimePairs.TurnReading.exactN_pos
#print axioms FieldTarget.PrimePairs.TurnReading.density_factor
#print axioms FieldTarget.PrimePairs.TurnReading.exact_rounding
#print axioms FieldTarget.PrimePairs.TurnReading.exact_cost
#print axioms FieldTarget.PrimePairs.TurnReading.exact_finite_iff
#print axioms FieldTarget.PrimePairs.TurnReading.exact_obstruction
#print axioms FieldTarget.PrimePairs.TurnReading.exact_det_iff
