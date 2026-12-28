import OrbJoin
import OrbWindows

/-!
# Reconnect the finite schedule to the arithmetic theorem

This supported route replaces the aggregate matrix input by an explicit
finite schedule argument. It still uses the upstream crossing-to-patch
construction, separator, host, geometry, and the analytic recovery.
-/
noncomputable section
namespace PrimeOrb.Schedule
open FieldTarget

theorem obstruction : RootedPrice.Obstruction :=
  RootedPrice.obstruction no_crossing

theorem failure : Four.Failure :=
  fun h => RootedPrice.cannot_buy obstruction (h.buy rfl)

theorem square : Four.Square :=
  Four.failure_iff_square.mp failure

theorem pair : type_of% (@OrbArithmetic.price_pair) :=
  Four.pair (Four.of_failure failure)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  Four.of_order_failure failure

end PrimeOrb.Schedule
end

#print axioms PrimeOrb.Schedule.obstruction
#print axioms PrimeOrb.Schedule.failure
#print axioms PrimeOrb.Schedule.square
#print axioms PrimeOrb.Schedule.pair
#print axioms PrimeOrb.Schedule.statement
