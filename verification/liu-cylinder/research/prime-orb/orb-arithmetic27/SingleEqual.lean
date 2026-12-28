import SingleBook

/-! ## The two reports agree exactly for every choice of terminals

Uses Prime Orb counts in OrbReturns and the cyclic observations in OrbLastMask.
-/
noncomputable section
namespace OrbArithmetic.Single
open OrbDelay OrbDelay.Cyclic OrbDelay.SignCount ThreeLetters OrbCounts
open OrbArithmetic.Signed OrbArithmetic.Cylinders
open DelayedWords CompleteLevels
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
variable {d b n : ℕ}
variable (P : Type) [Field P]

variable (R : Type) [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

/-- A common first cylinder suffices, with independent admissible
terminals and no constraints on how the choices depend on the input. -/
theorem equal (e : Packing d b) (t : Picks d b n) (u : Choices d b n) :
    both P e t = Cylinders.totals P R e u := by
  funext x i
  refine Prod.ext (funext fun j => ?_) rfl
  change (plain (parts P ((e (x i)).1 j) (t x i j)),
    turned (parts P ((e (x i)).1 j) (t x i j))) =
    addParts (part P R ((e (x i)).1 j) (u x i j))
  rw [plain_eq,turned_eq,Cylinders.formula]

theorem equal_first (e : Packing d b) (t : Picks d b n) (u : Choices d b n) :
    Single.first P e t = Cylinders.first P R e u := by
  funext x i
  rw [display_eq,Cylinders.first_eq]

#print axioms equal
#print axioms equal_first
end OrbArithmetic.Single
