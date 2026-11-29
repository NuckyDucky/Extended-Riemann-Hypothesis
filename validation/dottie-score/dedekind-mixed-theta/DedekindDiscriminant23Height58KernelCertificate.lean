import Discriminant23RefinedIntegerComparison
import Height58IntegerTrace.ArchiveChecked

namespace FieldTarget

open Metric

theorem height58_refined_coefficients_enclosed : Height58RefinedCoefficientsEnclosed :=
  height58_refined_coefficients_of_integer_checks height58_archived_trace_exact
    height58_archived_blocks_checked height58_archived_comparisons_checked

theorem discriminant23_height58_ne_zero_kernel
    {w : ℂ} (hw : w ∈ closedBall discriminant23Height58TaylorCenter discriminant23Height58TaylorRadius) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 :=
  discriminant23_height58_ne_zero_of_refined_coefficients height58_refined_coefficients_enclosed hw

#check @height58_refined_coefficients_enclosed
#check @discriminant23_height58_ne_zero_kernel
#print axioms height58_refined_coefficients_enclosed
#print axioms discriminant23_height58_ne_zero_kernel

end FieldTarget
