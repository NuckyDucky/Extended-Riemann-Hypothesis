import OrbFoundation
import OrbSketch

/-! ## A compatible price pair exists and the historical digit circuits apply -/
namespace OrbArithmetic
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget.WordTrial

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}

theorem price_exists :
    ∃ H : ColdPrice (AlgebraicClosure ℚ), H.ProductFormula :=
  Price.LocalProductFormula.global (OrbPriceInput.local_product OrbMatrixInput.matrix_obstruction)

omit [IsAlgClosed A] in
theorem reduction (Q : DigitPrime K) (hPF : H.ProductFormulaAt i) :
    ∃ J : ColdPrice (ZMod Q.q), IsReduction (H.global i) Q.res J :=
  hPF.exists_reduction Q.res (ZMod.ringHom_surjective Q.res)

theorem price_pair (Q : DigitPrime K) :
    ∃ (H : ColdPrice (AlgebraicClosure ℚ)) (i : K →+* AlgebraicClosure ℚ)
      (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J := by
  obtain ⟨H,h⟩ := price_exists
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J,hJ⟩ := reduction Q (h i)
  exact ⟨H,i,J,h i,hJ⟩

theorem circuits (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : HasDigitCircuits Q sa G J :=
  OrbDigitInput.digit AxisMirror.mirror Q hq sa G J

/-- With only the qualitative band input, the readout rules out excess.
The core-only version in OrbConclusion removes this input as well. -/
theorem no_excess_of_bands (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (bands : Bands K) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact exclude_with_sketch Transfer.transfer bands hPF hred (circuits Q hq sa _ J)

#print axioms price_exists
#print axioms price_pair
#print axioms circuits
#print axioms no_excess_of_bands
end OrbArithmetic
