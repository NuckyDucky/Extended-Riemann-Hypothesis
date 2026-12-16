import LiuCylinder
import FiniteGridERH

/-!
Comparison ONLY. This downstream file deliberately loads the original proof.
It is excluded from the replacement route and all its import and dependency counts.
-/
namespace FieldTarget.CompareRoutes
open PrimePairs

theorem same_field (K : Type) [Field K] [NumberField K] :
    LiuGrid.field K = FiniteGrid.field K := rfl

theorem same_line : LiuGrid.Line = FiniteGrid.Line := rfl

theorem bound_iff_grid : LiuPrime.Bound ↔ FiniteGrid.Line := LiuCylinder.grid_iff

theorem from_control (h : AxisSparse.Control) : LiuPrime.Bound :=
  LiuCylinder.criterion.mpr (AxisSparse.conclusion AxisSparse.signal h)

theorem from_matrix (h : RecoveryPrice.Obstruction) : LiuPrime.Bound :=
  from_control (Recovery.control_of_matrix h)

/-- This checks compatibility only. It pays the entire old tensor cost. -/
theorem old_proof_supplies_bound : LiuPrime.Bound :=
  from_matrix Recovery.matrix_obstruction

end FieldTarget.CompareRoutes

#print axioms FieldTarget.CompareRoutes.same_field
#print axioms FieldTarget.CompareRoutes.bound_iff_grid
#print axioms FieldTarget.CompareRoutes.from_control
#print axioms FieldTarget.CompareRoutes.from_matrix
#print axioms FieldTarget.CompareRoutes.old_proof_supplies_bound
