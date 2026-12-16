import LiuPrime
import LiuImport

/-!
Public conditional entry point. The input is phrased entirely in Mathlib.
No pricing, matrix obstruction or supplied all-field result is invoked here.
-/
namespace FieldTarget.LiuCylinder

open ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
theorem split_iff (p : Nat.Primes) : Splits K p ↔ LiuPrime.Split K p := by
  constructor
  · intro h v hv
    exact h v (Nat.Primes.coe_nat_injective hv)
  · intro h v hv
    exact h v (congrArg Subtype.val hv)

theorem weight_eq : LiuOneWeight.weight K = LiuPrime.weight K := by
  funext p
  rw [LiuOneWeight.split_formula, LiuPrime.weight, split_iff]
  rfl

theorem test_iff : LiuPrime.Test K ↔ LiuImport.Test K := by
  simp only [LiuImport.Test,weight_eq,LiuGaussian.Mesh,Nat.cast_ofNat]
  rfl

theorem field_iff : LiuPrime.Test K ↔ DedekindZetaRH K ∧ DedekindZetaRH ℚ :=
  (test_iff K).trans LiuImport.field_iff

theorem bound_iff : LiuPrime.Bound ↔ LiuImport.PrimeBound := by
  constructor
  · intro h L _ _ _
    exact (test_iff L).mp (h L)
  · intro h L _ _ _
    exact (test_iff L).mpr (h L)

theorem line (bound : LiuPrime.Bound) : LiuGrid.Line :=
  LiuImport.line (bound_iff.mp bound)

theorem conclusion (bound : LiuPrime.Bound) : _root_.ExtendedRiemannHypothesis.Statement :=
  LiuGrid.of_line (line bound)

theorem criterion : LiuPrime.Bound ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  ⟨conclusion,fun h => bound_iff.mpr (LiuImport.recover h)⟩

theorem grid_iff : LiuPrime.Bound ↔ LiuGrid.Line :=
  ⟨line,fun h => criterion.mpr (LiuGrid.of_line h)⟩

end FieldTarget.LiuCylinder

#print axioms FieldTarget.LiuCylinder.field_iff
#print axioms FieldTarget.LiuCylinder.conclusion
#print axioms FieldTarget.LiuCylinder.criterion
#print axioms FieldTarget.LiuCylinder.grid_iff
