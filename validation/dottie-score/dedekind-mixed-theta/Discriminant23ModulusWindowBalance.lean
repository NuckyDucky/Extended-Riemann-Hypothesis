import Discriminant23ContourWindow
import Discriminant23PaintedFrobenius

/-! The two-cutoff score is centered by the split-prime mass of the
quadratic base. The standard S3 trace has mean zero on each sign fiber. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset RampPrimeWindow

noncomputable section

private abbrev S3 := Equiv.Perm (Fin 3)
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Rational residue weights, which are constant on a sign fiber, have
zero pairing with the standard trace on that fiber. -/
theorem s3_trace_sum_on_sign_fiber (s : ℤˣ) :
    ∑ g ∈ (univ : Finset S3).filter (fun g ↦ Equiv.Perm.sign g = s),
      s3StandardTrace g = 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem s3_even_fiber_has_distinct_traces :
    ∃ g h : S3, Equiv.Perm.sign g = 1 ∧ Equiv.Perm.sign h = 1 ∧
      s3StandardTrace g = 2 ∧ s3StandardTrace h = -1 := by
  decide +kernel

/-- The modulus-23 quadratic comparison measures the total. The contour
reads six times the excess of the nonsplit part over two thirds of it. -/
theorem discriminant23_class_contour_eq_quadratic_balance {c : ℝ} (hc : 1 < c) (u : ℝ) :
    let x := Real.exp u
    let m := ⌊2 * x⌋₊
    let total := twoCutoffPrimeMass (relativeGoodSplitPrimes F23 L23 m) x
    let nonsplit := twoCutoffPrimeMass (relativeGoodNonsplitPrimes F23 L23 m) x
    2 * classPrimeContourReading c u = 6 * (nonsplit - (2 / 3) * total) := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  dsimp only
  rw [← classPrimeContourReading_eq_score hc u, relativeGoodTwoCutoffScore_eq_mass,
    discriminant23_galois_field_finrank, discriminant23QuadraticSubfield_finrank]
  push_cast
  ring

#print axioms s3_trace_sum_on_sign_fiber
#print axioms s3_even_fiber_has_distinct_traces
#print axioms discriminant23_class_contour_eq_quadratic_balance

end
end SuperZetaResearch.Discriminant23SplitMass
