import LiuPolynomialAverage
import LiuAverageGaussian
import LiuCylinder

/-! Join the factorial criterion to the grid. This leaves the simultaneous
upper estimate as the input. The phase normalization agrees definitionally
with the earlier marked height. -/
namespace FieldTarget.LiuJoint

theorem same_height : LiuAverage.dottieHeight = SuperZeta.StirlingCorrection.dottieHeight := rfl

theorem criterion : LiuPolynomialAverage.All ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  LiuPolynomialAverage.iff_bound.trans LiuCylinder.criterion

end FieldTarget.LiuJoint
#print axioms FieldTarget.LiuJoint.same_height
#print axioms FieldTarget.LiuJoint.criterion
