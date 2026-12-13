import FixedDottieBudget

/-!
# Executable check of one finite Dottie grid

Each record stores one measured vector and one proposed inverse column.
Indexing by the finite grid forces one record at every prescribed address.
-/

namespace FieldTarget.FixedDottieMesh

structure DiskRecord (m : ℕ) where
  d : ℕ
  b : Fin d → ℚ × ℚ
  A : Fin m → ℚ × ℚ

abbrev GridData (N H m : ℕ) := ↥(grid N H) → DiskRecord m

/-- Exact arithmetic over the complete set of addresses. -/
def checkGrid (N H m S n : ℕ) (B : ℚ) (D : GridData N H m) : Bool :=
  decide (∀ a : ↥(grid N H), checkAt a.val B S n (D a).A (D a).b = true)

theorem checkGrid_iff (N H m S n : ℕ) (B : ℚ) (D : GridData N H m) :
    checkGrid N H m S n B D = true ↔
      ∀ a : ↥(grid N H), checkAt a.val B S n (D a).A (D a).b = true := by
  simp only [checkGrid, decide_eq_true_eq]

/-- A column longer than the measured vector fails the size test. -/
theorem checkGrid_excess_length :
    checkGrid 0 0 1 1 1 1 (fun _ => ⟨2, fun _ => (1,0), fun _ => (1,0)⟩) = false := by
  decide +kernel

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.checkGrid_iff
#print axioms FieldTarget.FixedDottieMesh.checkGrid_excess_length
