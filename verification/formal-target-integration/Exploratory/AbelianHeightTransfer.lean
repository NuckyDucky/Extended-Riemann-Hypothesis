import FormalTargets.HeightConjecture
import FormalTargets.LangSilvermanConjecture

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def heightAbelianEquiv (F : Type) [Field F] : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F ≃ LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toFun C := { toOver := C.toOver, grp := C.grp, proper := C.proper, integral := C.integral }
  invFun C := { toOver := C.toOver, grp := C.grp, proper := C.proper, integral := C.integral }
  left_inv := by intro C; cases C; rfl
  right_inv := by intro C; cases C; rfl

#print axioms heightAbelianEquiv
theorem height_abelian_dimension {F : Type} [Field F] (C : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.dim (heightAbelianEquiv F C) = HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.dim C := by rfl

#print axioms height_abelian_dimension

end FormalTargetResearch
