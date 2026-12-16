import SignedPrimePairTower
import CylinderTwistPaint

/-! Quaternion test of the four twists on the minimal compositum.
Use the recorded i+j-k axis. Conjugation here rotates a given mark.
It does not assert equal masses for primes with different labels. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn MinimalCompositum Finset
open scoped Quaternion
noncomputable section

theorem field_read (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m) (hp : p ∈ shell m) :
    upperRead (twist p (2 * signedPrimeCoefficient P p * Real.log p)) =
      weight CommutatorField Upper p := by
  rw [weight_at_minimal P hm hp, restrictedMark, twist_filter]
  split <;> ring

theorem field_window (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    (∑ p ∈ shell m, upperRead (twist p (2 * signedPrimeCoefficient P p * Real.log p))) =
      score (weight CommutatorField Upper) m :=
  sum_congr rfl fun _ hp => field_read P hm hp

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.ij_coordinates
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_star
#print axioms FieldTarget.PrimePairs.TwistPaint.rootJ_cube
#print axioms FieldTarget.PrimePairs.TwistPaint.rootJ_gap
#print axioms FieldTarget.PrimePairs.TwistPaint.minusI_gap
#print axioms FieldTarget.PrimePairs.TwistPaint.read_xyz
#print axioms FieldTarget.PrimePairs.TwistPaint.twist_conjugates
#print axioms FieldTarget.PrimePairs.TwistPaint.conjugate_sum
#print axioms FieldTarget.PrimePairs.TwistPaint.twist_filter
#print axioms FieldTarget.PrimePairs.TwistPaint.correction_sum
#print axioms FieldTarget.PrimePairs.TwistPaint.field_read
#print axioms FieldTarget.PrimePairs.TwistPaint.field_window
