import FormalTargets.BombieriLangConjecture
import FormalTargets.BombieriLangHypersurface

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def projectiveVarietyEquiv (F : Type) [Field F] : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety F ≃ BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety F where
  toFun C := { M := C.M, ideal := C.ideal, isPrime := C.isPrime, homogeneous := C.homogeneous, relevant := C.relevant }
  invFun C := { M := C.M, ideal := C.ideal, isPrime := C.isPrime, homogeneous := C.homogeneous, relevant := C.relevant }
  left_inv := by intro C; cases C; rfl
  right_inv := by intro C; cases C; rfl

#print axioms projectiveVarietyEquiv

end FormalTargetResearch
