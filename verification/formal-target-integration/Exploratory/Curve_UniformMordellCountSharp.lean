import FormalTargets.BogomolovMiyaokaYau
import FormalTargets.UniformMordellCountSharp

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def curveEquiv_UniformMordellCountSharp (F : Type) [Field F] : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F ≃ UniformMordellCountSharp.Arithmetic.SmoothCurve F where
  toFun C := { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }
  invFun C := { X := C.X, hom := C.hom, smooth := C.smooth, proper := C.proper, integral := C.integral }
  left_inv := by intro C; cases C; rfl
  right_inv := by intro C; cases C; rfl

#print axioms curveEquiv_UniformMordellCountSharp
theorem genus_UniformMordellCountSharp {F : Type} [Field F] (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.genus (curveEquiv_UniformMordellCountSharp F C) = BogomolovMiyaokaYau.Arithmetic.SmoothCurve.genus C := by rfl

#print axioms genus_UniformMordellCountSharp

end FormalTargetResearch
