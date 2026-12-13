import FormalTargets.UniformMordellCount
import FormalTargets.UniformMordellCountSharp

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def uniformCurveEquiv (F : Type) [Field F] : UniformMordellCount.Arithmetic.SmoothCurve F ≃ UniformMordellCountSharp.Arithmetic.SmoothCurve F where
  toFun C := { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }
  invFun C := { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }
  left_inv := by intro C; cases C; rfl
  right_inv := by intro C; cases C; rfl

#print axioms uniformCurveEquiv
theorem uniform_points_equivalence (G : ℕ → ℕ) : UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G := by
  constructor
  · intro h F _ _ C hc
    exact h F ((uniformCurveEquiv F).symm C) hc
  · intro h F _ _ C hc
    exact h F (uniformCurveEquiv F C) hc

#print axioms uniform_points_equivalence

end FormalTargetResearch
