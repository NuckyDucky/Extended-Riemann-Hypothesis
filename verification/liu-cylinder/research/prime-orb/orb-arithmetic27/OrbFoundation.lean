import RootedPrice
import AxisPriceCold
import AxisPricePatch
import AxisReflection
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import OrbitJob

import AxisMirror
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Main

/-! Supply only. Proof excerpts adapted from RootedComparison and the first theorem
of RootedERH. No scale exclusion or extraction conclusion is imported from those files.
The local copies live under a separate namespace. See Sources.md for attribution. -/
namespace FieldTarget.OrbPriceInput
open FieldTarget.AxisPrice
set_option linter.concreteInstances false

open OAI.NumberTheory.Transcendence Tensor Diagonal Schanuel

theorem laws (nc : RootedPrice.Obstruction) : TensorPrice.Laws :=
  RootedPrice.laws nc

end FieldTarget.OrbPriceInput

#print axioms FieldTarget.OrbPriceInput.laws

/-
The planar minimizer and finite-device input are from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0),
Schanuel/Cube/{Plane,Amplification}.lean. AxisPriceLaws records
the lower geometric and transference estimates separately.
-/

/-!
# Local supply on the price axis

The geometric argument is over the given field. The only archimedean
obstruction used below is the fixed-radius statement derived from pairs.
The complex lift is arbitrary and serves only to evaluate a profile.
-/
namespace FieldTarget.OrbPriceInput
open FieldTarget.AxisPrice
set_option linter.concreteInstances false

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
theorem field_price (nc : RootedPrice.Obstruction) (e : K →+* ℂ) : ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  let : Laws := laws nc
  let := Geodesic.geometry e
  obtain ⟨p, hp⟩ := base (K := K)
  exact of_pairs e hp.dist hp.homog (pairs_of_square (reduction Challenge.wins hp))

end FieldTarget.OrbPriceInput

#print axioms FieldTarget.OrbPriceInput.of_pairs
#print axioms FieldTarget.OrbPriceInput.field_price

/-
The envelope sampler and the finite-to-global descent are from OpenAI
math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
See Price/Envelope/Wire.lean and Price/Descent.lean.
-/

/-!
# Price supply through the finite inequality

The field branch runs through the lower transaction laws, two tagged
tests, the uniform radius, the recursive cutoff, and the integer relay.
The final descent is the existing compactness argument.
-/
namespace FieldTarget.OrbPriceInput
open FieldTarget.AxisPrice
set_option linter.concreteInstances false

open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- An identity sample on any embedded number field. -/
theorem at_identity (nc : RootedPrice.Obstruction) (K : Subfield ℂ) [NumberField K] :
    ∃ C : ColdPrice K, C.ProductFormulaAt (RingHom.id K) := by
  obtain ⟨C, rad, tp⟩ := field_price nc K.subtype
  exact ⟨C, thermalize C (height rad) tp⟩

theorem local_product (nc : RootedPrice.Obstruction) : Price.LocalProductFormula := by
  intro K _ _
  exact at_identity nc K

theorem at_embedding (nc : RootedPrice.Obstruction) {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A]
    [Algebra.IsAlgebraic ℚ A] (i : K →+* A) :
    ∃ C : ColdPrice A, C.ProductFormulaAt i := by
  obtain ⟨C, h⟩ := Price.LocalProductFormula.global (A := A) (local_product nc)
  exact ⟨C, h i⟩

end FieldTarget.OrbPriceInput

#print axioms FieldTarget.OrbPriceInput.at_identity
#print axioms FieldTarget.OrbPriceInput.local_product
#print axioms FieldTarget.OrbPriceInput.at_embedding

/-!
# The pulse and clock stages with the same signed scalar gates

Composition through the pulse interfaces adapted from OpenAI math,
Resonance/Pulse, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. All fan instances here use the project's arithmetic split.
-/
namespace FieldTarget.OrbDigitInput
open NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Resonance Reflection.Mirror Primes

theorem pulse (mirrorBound : MirrorBound) : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct AxisReflection.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed AxisReflection.splitting⟩

theorem digit (mb : OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MirrorBound) {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  have reads : FiniteRead := finiteRead
  exact OrbitJob.digit AxisReflection.splitting (pulse mb) Q hq sa H J

end FieldTarget.OrbDigitInput

#print axioms FieldTarget.OrbDigitInput.pulse
#print axioms FieldTarget.OrbDigitInput.digit

/-!
# From cylinder matrix products to the all-field theorem

The host, patch and two compression phases are from OpenAI math,
Tensor/Diagonal (Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1).
This specializes the argument of Final.lean directly to a list of cylinder
matrix offers. The product obstruction alone is passed to the field side.
-/

namespace FieldTarget.OrbMatrixInput
open Filter NumberField
open OAI.NumberTheory.Transcendence Tensor Diagonal

/-- Every choice of code is defeated at once on unboundedly many widths.
The two cuts need precisely the same scale, host and final input. -/
theorem matrix_obstruction : RootedPrice.Obstruction := by
  by_contra fail
  have patch := CrossingImpliesPatch.assemblyStep (by
    intro A D hD
    refine ⟨2*A+9, ?_⟩
    have good : ∀ᶠ w : ℕ in atTop, RootedPrice.Fit A D w := by
      by_contra bad
      exact fail ⟨A,D,hD,not_eventually.mp bad⟩
    exact good.mono fun _ h => RootedPrice.local_rule h)
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have comp := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep patch
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨a,cut⟩ := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso comp
  obtain ⟨b,recut⟩ := Recut.assemblyStep comp
  obtain ⟨s,large⟩ := Scale.exists_large (max a b)
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨A,small,fast,before⟩ := cut s ((max_le_iff.mp large).1) F hfast
  obtain ⟨B,hsize,hrun,after⟩ := recut s ((max_le_iff.mp large).2) A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h


end FieldTarget.OrbMatrixInput
#print axioms FieldTarget.OrbMatrixInput.matrix_obstruction
