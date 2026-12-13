import MinimalCompositumFields
import HuDottieFiniteRightEdgeLegacy

open FieldTarget

theorem minimalUpperRightEdge {w : ℂ} (hlo : 7 / 8 < w.re) (hhi : w.re < 1) :
    mixedThetaContinuation MinimalCompositum.Upper w ≠ 0 :=
  mixedThetaContinuation_ne_zero_above_seven_eighths MinimalCompositum.Upper hlo hhi

#check minimalUpperRightEdge
#print axioms minimalUpperRightEdge
