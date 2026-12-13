import AxisSignal
import AxisControl
import AxisPriceFinite

/-!
# The all-field statement via the prime cylinder

The comparison only needs recurrent log windows and the split-prime
band bound. The selector only needs the mean over a relative layer.
The two meet at the same scale and the same integral determinant.
The barrier still uses digit circuits, sensors and tensor pricing.
-/
namespace FieldTarget.PrimePairs.AxisCylinder

/-- Recover the cylinder comparison from the price at one embedding per field. -/
theorem control : AxisRoute.Control :=
  AxisControl.control (fun i => AxisPrice.at_embedding i)

/-- No external proof of ERH, individual nonidentity continuation, or
all-direction Chebotarev premise is passed into the assembly. -/
theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  AxisRoute.conclusion AxisSignal.signal control

/-- The same result with the normalization and quantifiers displayed. -/
theorem explicit_statement :
    ∀ (F : Type) [Field F] [NumberField F],
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

end FieldTarget.PrimePairs.AxisCylinder

#print axioms FieldTarget.PrimePairs.AxisCylinder.control
#print axioms FieldTarget.PrimePairs.AxisCylinder.supplied_erh
#print axioms FieldTarget.PrimePairs.AxisCylinder.explicit_statement
