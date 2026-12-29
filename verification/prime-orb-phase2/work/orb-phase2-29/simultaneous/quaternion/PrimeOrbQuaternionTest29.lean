import PrimeOrbQuaternionProduct29
import DirectProbe

/-!
# The actual four-site separator as an ordered-product test

The mark is a single function on all ordered quadruples, shared by
all the terms and by the crossed target. The fourth coefficient is the
first possible change after swapping the marked scan and its calibration.
-/
noncomputable section
namespace PrimeOrb.QuaternionScan
open Filter FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

variable {w r C D : ℕ}

def Marked (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
    (∀ j, Through (scan f (read (t j))) calibration 4) ∧
    (scan f target * calibration).coeff 4 ≠ (calibration * scan f target).coeff 4

/-- The same height and the same marking work in both directions. -/
theorem marked_iff (C : ℕ) (t : Fin r → Term w) :
    Separates C t ↔ Marked C t := by
  simp only [Marked, ne_eq, scan_four, scan_iff, pairing, Separates]

/-- Both polynomials can depend on the reading. Their horizontal
increments are linear in that reading, with a common integer mark. -/
def Doubled (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
    (∀ j, Through (scan f (read (t j))) (balanced f (read (t j))) 4) ∧
    ¬ Through (scan f target) (balanced f target) 4

theorem doubled_iff (C : ℕ) (t : Fin r → Term w) :
    Separates C t ↔ Doubled C t := by
  simp only [Doubled, diagonal_iff, Separates, pairing, ne_eq]

def OrderedTests (C D w : ℕ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Binary (t j)) → Marked C t

def Recurring : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop, OrderedTests C D w

theorem tests_iff (C D w : ℕ) : Tests C D w ↔ OrderedTests C D w := by
  simp only [Tests, OrderedTests, marked_iff]

theorem separation_iff : Separation ↔ Recurring := by
  simp only [Separation, Recurring, tests_iff]

theorem order_failure (h : Recurring) : Four.Failure :=
  fun b => Direct.cannot_buy (separation_iff.mpr h) (b.buy rfl)

/-- The recurring quaternion hypothesis remains explicit. -/
theorem price (h : Recurring) : type_of% (@OrbArithmetic.price_pair) :=
  Four.pair (Four.of_failure (order_failure h))

end PrimeOrb.QuaternionScan
end

#print axioms PrimeOrb.QuaternionScan.marked_iff
#print axioms PrimeOrb.QuaternionScan.doubled_iff
#print axioms PrimeOrb.QuaternionScan.tests_iff
#print axioms PrimeOrb.QuaternionScan.separation_iff
#print axioms PrimeOrb.QuaternionScan.price
