import OrbFour
import OrbInput
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification

/-!
# Price supply with the four-site input exposed

The field and descent steps adapt OrbFoundation and the device of OpenAI
math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The old suppliers remain in the imports for a dependency audit.
-/
noncomputable section
namespace PrimeOrb.Four
open FieldTarget FieldTarget.AxisPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis (ColdPrice)
open private Challenge.wins from OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000

theorem field_price (w : Witness) {K : Type} [Field K] [NumberField K] (e : K →+* ℂ) :
    ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  let : Laws := laws w
  let := Geodesic.geometry e
  obtain ⟨p, hp⟩ := base (K := K)
  exact OrbPriceInput.of_pairs e hp.dist hp.homog (pairs_of_square (reduction Challenge.wins hp))

end PrimeOrb.Four

namespace PrimeOrb.Four
open FieldTarget FieldTarget.AxisPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.Extraction
set_option linter.concreteInstances false

theorem local_product (w : Witness) : Price.LocalProductFormula := by
  intro K _ _
  obtain ⟨C, rad, tp⟩ := field_price w K.subtype
  exact ⟨C, thermalize C (height rad) tp⟩

theorem global_product (w : Witness) :
    ∃ H : ColdPrice (AlgebraicClosure ℚ), H.ProductFormula :=
  Price.LocalProductFormula.global (local_product w)

/-- Every digit choice uses the same global price and any chosen embedding. -/
theorem universal (w : Witness) :
    ∃ H : ColdPrice (AlgebraicClosure ℚ), H.ProductFormula ∧
      ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
        (i : K →+* AlgebraicClosure ℚ), ∃ J : ColdPrice (ZMod Q.q),
          IsReduction (H.global i) Q.res J := by
  obtain ⟨H,h⟩ := global_product w
  exact ⟨H, h, fun Q i => OrbArithmetic.reduction Q (h i)⟩

theorem pair (w : Witness) : type_of% (@_root_.OrbArithmetic.price_pair) := by
  intro K _ _ Q
  obtain ⟨H,h,r⟩ := universal w
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J,hJ⟩ := r Q i
  exact ⟨H,i,J,h i,hJ⟩

/-- Apply the exact two-input consumer template to the original target type. -/
theorem split
    (h₁ : type_of% (@_root_.FieldTarget.OrbMatrixInput.matrix_obstruction))
    (h₂ : type_of% (@_root_.FieldTarget.OrbPriceInput.local_product)) :
    type_of% (@_root_.OrbArithmetic.price_pair) := by
  intro K _ _ Q
  obtain ⟨H,h⟩ := Price.LocalProductFormula.global (A := AlgebraicClosure ℚ) (h₂ h₁)
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J,hJ⟩ := OrbArithmetic.reduction Q (h i)
  exact ⟨H,i,J,h i,hJ⟩

end PrimeOrb.Four
end
#print axioms PrimeOrb.Four.field_price
#print axioms PrimeOrb.Four.local_product
#print axioms PrimeOrb.Four.universal
#print axioms PrimeOrb.Four.pair
#print axioms PrimeOrb.Four.split
