import SexticQuaternionTriples
import CylinderQuaternionCorners

namespace PrimeHorn.Triples
open FieldTarget FieldTarget.CylinderWindows

/-- Mark the chronological positions on the right by i, j and k. Store the
total and the two pair sums that include the first position. -/
def threeReadings {R : Type*} [CommRing R] (a b c : Quaternion R) :
    Quaternion R × Quaternion R × Quaternion R :=
  let x := a*axisI
  let y := b*axisJ
  let z := c*axisK
  (x+y+z,x+y,x+z)

def undoThree {R : Type*} [CommRing R] (q : Quaternion R × Quaternion R × Quaternion R) :=
  ((q.2.1+q.2.2-q.1)*(-axisI), (q.1-q.2.2)*(-axisJ), (q.1-q.2.1)*(-axisK))

/-- The inverse uses no division, even when the total reading is zero. -/
theorem undo_three_readings {R : Type*} [CommRing R] (a b c : Quaternion R) :
    undoThree (threeReadings a b c) = (a,b,c) := by
  let x := a*axisI
  let y := b*axisJ
  let z := c*axisK
  change ((x+y+(x+z)-(x+y+z))*(-axisI), (x+y+z-(x+z))*(-axisJ),
    (x+y+z-(x+y))*(-axisK)) = _
  rw [show x+y+(x+z)-(x+y+z)=x by abel, show x+y+z-(x+z)=y by abel,
    show x+y+z-(x+y)=z by abel]
  have ei : (axisI : Quaternion R)*(-axisI) = 1 := by ext <;> simp [axisI]
  have ej : (axisJ : Quaternion R)*(-axisJ) = 1 := by ext <;> simp [axisJ]
  have ek : (axisK : Quaternion R)*(-axisK) = 1 := by ext <;> simp [axisK]
  simp only [x,y,z,mul_assoc,ei,ej,ek,mul_one]

/-- Use the actual two path poses at each prime to supply the three inputs.
The decoded triple preserves the full Frobenius marks in chronological order. -/
theorem three_actual_paints (P : PlaceChoices) (a b c : ℕ) :
    let q := paintedPath (sexticStep P)
    let atPrime := fun p => s3MarkedPaint (readStep (q p) (q (p+1)))
    undoThree (threeReadings (atPrime a) (atPrime b) (atPrime c)) =
      (s3MarkedPaint (sexticStep P a), s3MarkedPaint (sexticStep P b),
       s3MarkedPaint (sexticStep P c)) := by simp [undo_three_readings, readStep_on_path]

/-- Successive marked sums remember an arbitrary number of readings.
Each position may use its own recorded right unit. -/
def runningPaint {H : Type*} [Ring H] (Q J : ℕ → H) (k : ℕ) :=
  ∑ n ∈ Finset.range k, Q n * J n

theorem undo_running_paint {H : Type*} [Ring H] (Q J Jinv : ℕ → H) (k : ℕ)
    (unitAt : J k * Jinv k = 1) :
    (runningPaint Q J (k+1) - runningPaint Q J k) * Jinv k = Q k := by
  simp only [runningPaint, Finset.sum_range_succ, add_sub_cancel_left, mul_assoc, unitAt, mul_one]

theorem ordered_prime_paints {N : ℕ} (P : PlaceChoices) (primeAt : ℕ → ℕ)
    (J Jinv : ℕ → Quaternion ℝ) (unitAt : ∀ k < N, J k * Jinv k = 1) :
    let Q := fun k => s3MarkedPaint (sexticStep P (primeAt k))
    ∀ k < N, (runningPaint Q J (k+1)-runningPaint Q J k)*Jinv k = Q k := by
  intro Q k hk
  exact undo_running_paint Q J Jinv k (unitAt k hk)

end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.undo_three_readings
#print axioms PrimeHorn.Triples.three_actual_paints
#print axioms PrimeHorn.Triples.ordered_prime_paints
