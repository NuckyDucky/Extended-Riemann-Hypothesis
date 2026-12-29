import PrimeOrbThreeFlags29

/-! # Small-width heights for this two-flag room test -/
noncomputable section
namespace PrimeOrb.ThreeExtra
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
variable {w b h i m P Q : ℕ}

theorem height67 (hw : 5 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 67 t :=
  full_plan hw (show Plan 5 2 4 61 3 6 86 by unfold Plan Flags.Room; decide) t full ht

theorem height48 (hw : 6 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 48 t :=
  full_plan hw (show Plan 6 2 4 42 6 6 342 by unfold Plan Flags.Room; decide) t full ht

theorem height38 (hw : 7 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 38 t :=
  full_plan hw (show Plan 7 3 3 33 3 22 342 by unfold Plan Flags.Room; decide) t full ht


end PrimeOrb.ThreeExtra
end
#print axioms PrimeOrb.ThreeExtra.height67
#print axioms PrimeOrb.ThreeExtra.height48
#print axioms PrimeOrb.ThreeExtra.height38
