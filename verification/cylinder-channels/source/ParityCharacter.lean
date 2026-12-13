import Discriminant23QuadraticResidue
import CylinderCornerReadout

namespace CylinderBand.Twelve

open PrimeHorn FieldTarget DyadicPrimeWindow IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped Classical NumberField

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local instance (priority := 5000) : DecidableEq (Fin 3) := instDecidableEqFin 3
local instance (priority := 5000) (n : ℕ) : DecidableEq (ZMod n) := ZMod.decidableEq n

/-- The sign test for the actual unramified sextic Frobenius is the
degree-one test in the discriminant −23 quadratic subfield. -/
theorem sexticStep_even_iff_isSquare_mod23 (P : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) :
    Equiv.Perm.sign (sexticStep P p) = 1 ↔ IsSquare (p : ZMod 23) := by
  let J := cutoffRationalPrime hp
  let Q := (P p hp).lower
  have hsign : Equiv.Perm.sign (sexticStep P p) = 1 ↔ Q.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
    FieldTarget.CylinderWindows.actual_step_even_iff_residue_degree_one P hp h23
  let : J.asIdeal.IsMaximal := J.isMaximal
  let : Q.asIdeal.IsPrime := Q.isPrime
  let : Q.asIdeal.LiesOver J.asIdeal := (P p hp).lower_over
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hdeg := Ideal.inertiaDegIn_eq_inertiaDeg J.asIdeal Q.asIdeal Gal(F23/ℚ)
  rw [hsign, ← hdeg]
  exact quadratic_inertiaDegIn_eq_one_iff_square_mod23 hp h23

/-- The middle trace-column coefficient agrees with the quadratic
Dirichlet character at every unramified prime. -/
theorem parityCharacter_eq (P : PlaceChoices) {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (A (col (kindAt P p)) 1 : ℂ) = quadraticCharacter23 p := by
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let : Fact p.Prime := ⟨hp⟩
  have hrow := (row_values (Sieve.atPrime P p)).1
  rw [Sieve.prime_paint P hp h23] at hrow
  change A (col (kindAt P p)) 1 = det (sexticStep P p) at hrow
  rw [hrow, quadraticCharacter23, MulChar.ringHomComp_apply]
  have he := sexticStep_even_iff_isSquare_mod23 P hp h23
  by_cases h : IsSquare (p : ZMod 23)
  · have hne : (p : ZMod 23) ≠ 0 := ZMod.prime_ne_zero 23 p h23.symm
    have hc := (quadraticChar_one_iff_isSquare hne).mpr h
    have hl : det (sexticStep P p) = 1 := by
      unfold det
      exact ite_eq_left (he.mpr h)
    rw [hl, hc]
    norm_num
  · have hs : Equiv.Perm.sign (sexticStep P p) ≠ 1 := fun hs => h (he.mp hs)
    have hc := quadraticChar_neg_one_iff_not_isSquare.mpr h
    have hl : det (sexticStep P p) = -1 := by
      unfold det
      exact ite_eq_right hs
    rw [hl, hc]
    norm_num

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.sexticStep_even_iff_isSquare_mod23
#print axioms CylinderBand.Twelve.parityCharacter_eq
