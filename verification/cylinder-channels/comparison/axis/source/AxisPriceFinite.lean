/-
The envelope sampler and the finite-to-global descent are from OpenAI
math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
See Price/Envelope/Wire.lean and Price/Descent.lean.
-/
import AxisPriceField
import AxisPricePatch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent

/-!
# Price supply through the finite inequality

The field branch runs through the lower transaction laws, two tagged
tests, the uniform radius, the recursive cutoff, and the integer relay.
The final descent is the existing compactness argument.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- An identity sample on any embedded number field. -/
theorem at_identity (K : Subfield ℂ) [NumberField K] :
    ∃ C : ColdPrice K, C.ProductFormulaAt (RingHom.id K) := by
  obtain ⟨C, rad, tp⟩ := field_price K.subtype
  exact ⟨C, thermalize C (height rad) tp⟩

theorem local_product : Price.LocalProductFormula := by
  intro K _ _
  exact at_identity K

theorem at_embedding {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A]
    [Algebra.IsAlgebraic ℚ A] (i : K →+* A) :
    ∃ C : ColdPrice A, C.ProductFormulaAt i := by
  obtain ⟨C, h⟩ := Price.LocalProductFormula.global (A := A) local_product
  exact ⟨C, h i⟩

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.at_identity
#print axioms FieldTarget.AxisPrice.local_product
#print axioms FieldTarget.AxisPrice.at_embedding
