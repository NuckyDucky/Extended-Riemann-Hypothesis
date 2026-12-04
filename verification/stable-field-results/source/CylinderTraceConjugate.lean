import PrimeHornRankArrivals

namespace PrimeHorn
open FieldTarget

theorem trace_conjugate_square (g : Equiv.Perm (Fin 3)) :
    s3StandardTrace g * s3StandardTrace g⁻¹ =
      1 + (Equiv.Perm.sign g : ℤˣ) + s3StandardTrace g := by
  have hc : ∀ a : Equiv.Perm (Fin 3), s3StandardTrace a * s3StandardTrace a⁻¹ =
      1 + ((Equiv.Perm.sign a : ℤˣ) : ℤ) + s3StandardTrace a := by decide +kernel
  exact hc g

end PrimeHorn

#print axioms PrimeHorn.trace_conjugate_square
