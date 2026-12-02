import PrimeHornFrobenius

namespace PrimeHorn.PrefixEnvelope

/-! The two discriminant −23 forms have leading coefficients a = 1, 2.
Completing the square gives 4 a p = (2 a x + y)² + 23 y².
Simultaneous negation of x,y allows y ≥ 0. Both signs of the square root
are tested modulo 2a. This classifier never evaluates the cubic. -/
def formHit (a p : ℕ) : Bool :=
  let d := 4 * a * p
  (List.range ((d/23).sqrt + 1)).any fun y =>
    let r := (d - 23*y*y).sqrt
    r*r + 23*y*y == d && (r % (2*a) == y % (2*a) || (r+y) % (2*a) == 0)

def panelPrimes := (primesBelow 303).filter (151 < ·)
def formGreens := (panelPrimes.filter (formHit 1)).toFinset
def formCycles := (panelPrimes.filter (formHit 2)).toFinset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem finite_form_audit :
    formGreens = {167,173,211,223,271} ∧
    formCycles = {163,179,193,197,233,239,257,269,277} ∧
    (panelPrimes.all fun p =>
      (formHit 1 p == (cubicRootCount p == 3)) &&
      (formHit 2 p == (cubicRootCount p == 0))) = true := by decide +kernel

end PrimeHorn.PrefixEnvelope

#print axioms PrimeHorn.PrefixEnvelope.finite_form_audit
