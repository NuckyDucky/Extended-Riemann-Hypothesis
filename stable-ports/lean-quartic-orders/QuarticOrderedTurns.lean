import HiddenQuarticQuaternion
import QuarticHamilton

namespace SuperZeta.QuarticOrderedTurns
noncomputable section
open QuarticTurn ReflectedGaussianReading RingReversibility GaussianRingMidpoint
open scoped ComplexConjugate

/-- This reading has the fixed quartic's full theta integral and raw Dirichlet total.
    Its input is recovered through the original super-zeta chart. -/
def reading (ξ : Set.range address) : Quaternion ℝ :=
  let q := inChart (fun x => HiddenQuarticQuaternion.hidden x.val) ξ
  pack q.1 q.2

theorem fixed_input_test (x : Input) :
    jk (reading (chart x)) ≠ kj (reading (chart x)) ↔ completed x.val ≠ 0 := by
  unfold reading
  rw [same_reading]
  exact (order_eq_iff _ _).not

theorem ring_exclusion_iff :
    (∀ w, ∀ hw : w ∈ rightRing,
      jk (reading (chart (inputOfRing hw))) ≠ kj (reading (chart (inputOfRing hw)))) ↔
    ∀ w ∈ rightRing, completed w ≠ 0 := by
  constructor
  · exact fun disorder w hw => (fixed_input_test (inputOfRing hw)).mp (disorder w hw)
  · exact fun clear w hw => (fixed_input_test (inputOfRing hw)).mpr (clear w hw)

end
end SuperZeta.QuarticOrderedTurns

#print axioms SuperZeta.QuarticOrderedTurns.order_difference
#print axioms SuperZeta.QuarticOrderedTurns.order_difference_after_paint
#print axioms SuperZeta.QuarticOrderedTurns.recover_from_orders
#print axioms SuperZeta.QuarticOrderedTurns.zero_orders
#print axioms SuperZeta.QuarticOrderedTurns.order_eq_iff
#print axioms SuperZeta.QuarticOrderedTurns.fixed_input_test
#print axioms SuperZeta.QuarticOrderedTurns.ring_exclusion_iff
