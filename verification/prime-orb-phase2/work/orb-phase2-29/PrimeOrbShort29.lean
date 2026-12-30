import PrimeOrbFlags29
import PrimeOrbFlagHeight29

/-!
# Height and list length for the two-strip construction

All rates apply to arbitrary signed lists of the specified size. The
two integer boxes use different heights at the same common cut.
-/
noncomputable section
namespace PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}


theorem to_feasible {v : Fin r → ℕ} (f : LowHeight.Fits v w b h) : Feasible v w b h := by
  obtain ⟨i,m,hm,hn,first,second⟩ := f
  exact ⟨i,m,hm,hn,first,second⟩

theorem height86 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+25 ≤ 3*w) : Separates 86 t := by
  apply transport t ht (by omega) (b := 5) (h := 79) (by decide) (by decide)
  exact fun v hv => (LowHeight.height86 v hv hr).imp to_feasible to_feasible

theorem height58 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+52 ≤ 3*w) : Separates 58 t := by
  apply transport t ht (by omega) (b := 4) (h := 52) (by decide) (by decide)
  exact fun v hv => (LowHeight.height58 v hv hr).imp to_feasible to_feasible

theorem height25060 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+97 ≤ 8*w) : Separates 25060 t := by
  apply transport t ht (by omega) (b := 38) (h := 25020) (by decide) (by decide)
  exact fun v hv => (LowHeight.height25060 v hv hr).imp to_feasible to_feasible

theorem height2246 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+161 ≤ 8*w) : Separates 2246 t := by
  apply transport t ht (by omega) (b := 19) (h := 2225) (by decide) (by decide)
  exact fun v hv => (LowHeight.height2246 v hv hr).imp to_feasible to_feasible

theorem height241705 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+361 ≤ 18*w) : Separates 241705 t := by
  apply transport t ht (by omega) (b := 96) (h := 241607) (by decide) (by decide)
  exact fun v hv => (LowHeight.height241705 v hv hr).imp to_feasible to_feasible

theorem height81866 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+451 ≤ 18*w) : Separates 81866 t := by
  apply transport t ht (by omega) (b := 66) (h := 81798) (by decide) (by decide)
  exact fun v hv => (LowHeight.height81866 v hv hr).imp to_feasible to_feasible

end PrimeOrb.Flags
end
#print axioms PrimeOrb.Flags.height86
#print axioms PrimeOrb.Flags.height58
#print axioms PrimeOrb.Flags.height25060
#print axioms PrimeOrb.Flags.height2246
#print axioms PrimeOrb.Flags.height241705
#print axioms PrimeOrb.Flags.height81866
