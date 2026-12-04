import PrimeHornOrderedPathArithmetic

namespace PrimeHorn

open FieldTarget Finset MeasureTheory Set DyadicPrimeWindow

noncomputable section

def decodedPrimeTrace (places : PlaceChoices) (p : ℕ) :=
  s3StandardTrace (readStep (paintedPath (sexticStep places) p)
    (paintedPath (sexticStep places) (p+1)))

theorem decodedPrimeTrace_eq_Frobenius (places : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) :
    decodedPrimeTrace places p =
      discriminant23StandardTrace (discriminant23RationalFrobenius (places p hp).upper) := by
  rw [decodedPrimeTrace, readStep_on_path, sexticStep, dite_eq_left ⟨hp,h23⟩]
  rfl

def traceCount (places : PlaceChoices) (trace : ℤ) (m : ℕ) : ℕ :=
  ((range (m+1)).filter fun p => (p.Prime ∧ p ≠ 23) ∧
    decodedPrimeTrace places p = trace).card


end
end PrimeHorn

#print axioms PrimeHorn.decodedPrimeTrace_eq_Frobenius
#print axioms PrimeHorn.traceCount
