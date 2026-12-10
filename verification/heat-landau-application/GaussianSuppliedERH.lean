import GaussianAllFieldReceiver
import FormalTargets.ExtendedRiemannHypothesis

namespace FieldTarget

/-- Exact supplied ERH goal. Each arbitrary field uses the original
regularization and reflection suppliers through the Gaussian receiver. -/
theorem supplied_erh_of_all_field_gaussian_areas
    (h : ∀ (K : Type) [Field K] [NumberField K], AllFieldGaussianAreaBudget K) :
    ExtendedRiemannHypothesis.Statement := by
  intro K _ _
  exact allFieldGaussian_regularized_line K (h K)

end FieldTarget

#print axioms FieldTarget.supplied_erh_of_all_field_gaussian_areas
