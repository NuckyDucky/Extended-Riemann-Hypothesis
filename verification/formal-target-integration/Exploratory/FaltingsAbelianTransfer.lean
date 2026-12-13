import FormalTargets.EffectiveFaltings
import FormalTargets.EffectiveFaltingsCosets

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def faltingsAbelianEquiv (F : Type) [Field F] : EffectiveFaltings.AbelianSetting.AbelianVariety F ≃ EffectiveFaltingsCosets.AbelianSetting.AbelianVariety F where
  toFun C := { toGrp := C.toGrp, proper := C.proper, integral := C.integral }
  invFun C := { toGrp := C.toGrp, proper := C.proper, integral := C.integral }
  left_inv := by intro C; cases C; rfl
  right_inv := by intro C; cases C; rfl

#print axioms faltingsAbelianEquiv

end FormalTargetResearch
