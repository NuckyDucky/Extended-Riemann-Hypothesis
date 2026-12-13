import CylinderBalanced
import RootedComparison
import RecoveryTower
import AxisMirror

/-!
# The remaining integer test suffices for the all-field theorem

This file keeps the field argument conditional. It imports the definition
of a four-site table, without the host, patch, or compression proofs.
The price, mirror, digit and analytic developments are still used.
-/

namespace FieldTarget.CylinderTest
open Filter NumberField PrimePairs

theorem control (h : Remaining) : AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,wins⟩ := AxisCollision.wins (remaining_iff.mp h) AxisMirror.mirror K
  refine ⟨Q.q,Q.prime_q,AxisCofinal.control Q ?_⟩
  intro P
  obtain ⟨C,late⟩ := wins P
  exact ⟨C,(AxisCofinal.fibres Q.prime_q.one_lt late).frequently⟩

theorem erh_of_remaining (h : Remaining) : _root_.ExtendedRiemannHypothesis.Statement :=
  Recovery.conclusion (Recovery.line (control h))

theorem erh_of_core (h : Core) : _root_.ExtendedRiemannHypothesis.Statement :=
  erh_of_remaining (reduce.mpr (core_iff_separation.mp h))

theorem erh_of_collisions (h : Collisions) : _root_.ExtendedRiemannHypothesis.Statement :=
  erh_of_remaining (reduce.mpr (counts_iff_separation.mp (collisions_iff_counts.mp h)))

theorem erh_of_balanced (h : BalancedCounts) : _root_.ExtendedRiemannHypothesis.Statement :=
  erh_of_collisions (balanced_iff_collisions.mp h)

end FieldTarget.CylinderTest

#check FieldTarget.CylinderTest.erh_of_remaining
#print axioms FieldTarget.CylinderTest.control
#print axioms FieldTarget.CylinderTest.erh_of_remaining

#check FieldTarget.CylinderTest.erh_of_core
#print axioms FieldTarget.CylinderTest.erh_of_core
#check FieldTarget.CylinderTest.erh_of_collisions
#print axioms FieldTarget.CylinderTest.erh_of_collisions

#check FieldTarget.CylinderTest.erh_of_balanced
#print axioms FieldTarget.CylinderTest.erh_of_balanced
