/-
The planar minimizer and finite-device input are from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0),
Schanuel/Cube/{Plane,Amplification}.lean. AxisPriceLaws records
the lower geometric and transference estimates separately.
-/
import AxisPriceLaws
import AxisPriceCold
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification

/-!
# Local supply on the price axis

The geometric argument is over the given field. The only archimedean
obstruction used below is the fixed-radius statement derived from pairs.
The complex lift is arbitrary and serves only to evaluate a profile.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis (ColdPrice)
open private Challenge.wins from OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification

variable {K : Type} [Field K] [NumberField K]

theorem of_pairs [Laws] (e : K →+* ℂ) {p : Price K Plane} (metric : p.d = dist)
    (hom : Homog p) (pairs : Pairs p) :
    ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  obtain ⟨C, h, tp⟩ := convert metric hom e
  exact ⟨C, radius metric hom pairs h, tp⟩

/-- Applies to every number field equipped with a complex embedding. -/
theorem field_price (e : K →+* ℂ) : ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  let : Laws := laws
  let := Geodesic.geometry e
  obtain ⟨p, hp⟩ := base (K := K)
  exact of_pairs e hp.dist hp.homog (pairs_of_square (reduction Challenge.wins hp))

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.of_pairs
#print axioms FieldTarget.AxisPrice.field_price
