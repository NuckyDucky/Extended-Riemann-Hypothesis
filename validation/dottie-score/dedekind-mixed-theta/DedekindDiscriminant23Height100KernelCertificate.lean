import Height100IntegerTrace.ArchiveChecked
import Discriminant23Height100IntegerComparison

namespace FieldTarget

open Metric

theorem height100_taylor_coefficients_enclosed : Height100TaylorCoefficientsEnclosed :=
  height100_coefficients_of_integer_checks height100_archived_trace_exact
    height100_archived_blocks_checked height100_archived_comparisons_checked

theorem discriminant23_height100_ne_zero_kernel
    {w : ℂ} (hw : w ∈ closedBall discriminant23Height100Center discriminant23Height100TaylorRadius) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 :=
  discriminant23_height100_ne_zero_of_exact_coefficients height100_taylor_coefficients_enclosed hw

#check @height100_taylor_coefficients_enclosed
#check @discriminant23_height100_ne_zero_kernel
#print axioms height100_taylor_coefficients_enclosed
#print axioms discriminant23_height100_ne_zero_kernel

end FieldTarget
