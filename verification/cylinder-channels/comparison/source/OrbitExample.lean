import OrbitCenters

/-!
# A common center for the first three physical exponents

The least common multiple of 50, 51 and 52 gives the shifted exponent
66300. No huge powers of t need to be evaluated.
-/
namespace FieldTarget.OrbitExample
open OrbitRescale
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

theorem labels :
    exponent 1326 0 = 66250 ∧ exponent 1300 1 = 66250 ∧ exponent 1275 2 = 66250 := by
  decide +kernel

theorem centers (t : ℕ) :
    Xval (t^1326) 1 = (t:ℝ)^132600 ∧
    Xval (t^1300) (t^1300) = (t:ℝ)^132600 ∧
    Xval (t^1275) ((t^1275)^2) = (t:ℝ)^132600 := by
  have center : Xval t (t ^ 66250) = (t:ℝ)^132600 := by
    rw [Xval,Nat.cast_pow,← pow_mul,← pow_add]
  have hx (A J : ℕ) (ha : 2 ≤ A) (he : exponent A J = 66250) :
      Xval (t^A) ((t^A)^J) = (t:ℝ)^132600 := by
    rw [← scale ha J,he,center]
  exact ⟨by simpa only [pow_zero] using hx 1326 0 (by decide) labels.1,
    by simpa only [pow_one] using hx 1300 1 (by decide) labels.2.1,
    hx 1275 2 (by decide) labels.2.2⟩

theorem readings {t : ℕ} (ht : 1 ≤ t) (q d : ℕ) (H C : Band) (w : Nat.Primes → ℝ) :
    BandExcess t (t^66250) q H C d w ↔
      OrbitCenters.Reading q 1326 0 t d H C w ∧
      OrbitCenters.Reading q 1300 1 t d H C w ∧
      OrbitCenters.Reading q 1275 2 t d H C w := by
  have hx (A J : ℕ) (ha : 2 ≤ A) (he : exponent A J = 66250) :
      OrbitCenters.Reading q A J t d H C w ↔ BandExcess t (t^66250) q H C d w := by
    rw [← he]
    exact (excess ha J ht q H C d w).symm
  rw [hx 1326 0 (by decide) labels.1, hx 1300 1 (by decide) labels.2.1,
    hx 1275 2 (by decide) labels.2.2, and_self, and_self]

end FieldTarget.OrbitExample

#print axioms FieldTarget.OrbitExample.labels
#print axioms FieldTarget.OrbitExample.centers
#print axioms FieldTarget.OrbitExample.readings
