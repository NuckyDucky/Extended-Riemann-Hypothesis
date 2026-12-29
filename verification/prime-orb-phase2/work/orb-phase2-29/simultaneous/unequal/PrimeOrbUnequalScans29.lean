import PrimeOrbUnequalHeight29
import PrimeOrbFlagScans29

/-! The reduced pointwise exponents use the same common marking theorem. -/
noncomputable section
namespace PrimeOrb.UnequalScans
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.QuaternionScan PrimeOrb.FlagScans
variable {r w : ℕ}

theorem height37 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+25 ≤ 3*w) :
    Marked 37 t ∧ Doubled 37 t ∧ Shared 37 t :=
  joined (Unequal.height37 t ht hr)

theorem height27 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 2*r+52 ≤ 3*w) :
    Marked 27 t ∧ Doubled 27 t ∧ Shared 27 t :=
  joined (Unequal.height27 t ht hr)

theorem height7286 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+97 ≤ 8*w) :
    Marked 7286 t ∧ Doubled 7286 t ∧ Shared 7286 t :=
  joined (Unequal.height7286 t ht hr)

theorem height749 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 5*r+161 ≤ 8*w) :
    Marked 749 t ∧ Doubled 749 t ∧ Shared 749 t :=
  joined (Unequal.height749 t ht hr)

theorem height65132 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+361 ≤ 18*w) :
    Marked 65132 t ∧ Doubled 65132 t ∧ Shared 65132 t :=
  joined (Unequal.height65132 t ht hr)

theorem height22775 (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 11*r+451 ≤ 18*w) :
    Marked 22775 t ∧ Doubled 22775 t ∧ Shared 22775 t :=
  joined (Unequal.height22775 t ht hr)

end PrimeOrb.UnequalScans
end
#print axioms PrimeOrb.UnequalScans.height37
#print axioms PrimeOrb.UnequalScans.height27
#print axioms PrimeOrb.UnequalScans.height7286
#print axioms PrimeOrb.UnequalScans.height749
#print axioms PrimeOrb.UnequalScans.height65132
#print axioms PrimeOrb.UnequalScans.height22775


