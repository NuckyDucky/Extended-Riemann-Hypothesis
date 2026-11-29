import Discriminant23RationalEulerLog
import Discriminant23RationalFrobenius

namespace FieldTarget

open IsDedekindDomain NumberField
open scoped NumberField BigOperators

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Compare the two actual class logarithms, after rational regrouping and
averaging, with the trace of every power of the rational Frobenius. -/
theorem discriminant23_rationalEulerLogCoeff_eq_trace
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23))
    (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(L23/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (n : ℕ) :
    discriminant23RationalEulerLogCoeff p n = (discriminant23StandardTrace (σ ^ n) : ℂ) := by
  classical
  let : q.asIdeal.LiesOver p.asIdeal := hq
  let : P.asIdeal.LiesOver q.asIdeal := hP
  have hOver : P.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans _ q.asIdeal _
  have hu := discriminant23_quadratic_unramified_at_rat_prime p hp q hq
  have hU := discriminant23_galois_unramified_at_rat_prime p hp P hOver
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg p P hOver hU σ hσ
  have hTop : σ ^ n = 1 ↔ P.asIdeal.inertiaDeg (𝓞 ℚ) ∣ n := by
    rw [← hOrder, orderOf_dvd_iff_pow_eq_one]
  have hBottom := discriminant23_frobenius_pow_fixes_quadratic_iff p hp q P hq hP σ hσ n
  simp only [discriminant23_rationalEulerLogCoeff_eq p q P hq hP hu n,
    discriminant23_standardTrace_eq_quadratic_indicators, hTop, hBottom]
  split_ifs <;> norm_num

/-- At every finite cutoff the filtered trace expansion is the expansion
of the rationally grouped coefficients of the two class Euler logarithms. -/
theorem discriminant23_rational_eulerLog_sum_eq_trace_sum
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23))
    (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(L23/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal)
    (x : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), discriminant23RationalEulerLogCoeff p n *
      x ^ n / (n : ℂ)) =
      ∑ n ∈ Finset.range (N + 1), discriminant23EulerLogTerm σ x n := by
  apply Finset.sum_congr rfl
  intro n _
  rw [discriminant23_rationalEulerLogCoeff_eq_trace p hp q P hq hP σ hσ,
    discriminant23EulerLogTerm]

/-- A rational prime power away from 23 contributes a coefficient of
absolute value at most two, before multiplication by the prime logarithm. -/
theorem discriminant23_rationalEulerLogCoeff_norm_le
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23)) (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(L23/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (n : ℕ) :
    ‖discriminant23RationalEulerLogCoeff p n‖ ≤ 2 := by
  classical
  rw [discriminant23_rationalEulerLogCoeff_eq_trace p hp q P hq hP σ hσ,
    discriminant23_standardTrace_eq_quadratic_indicators]
  by_cases he : σ ^ n = 1
  · have hFix : σ ^ n ∈ discriminant23QuadraticSubfield.fixingSubgroup :=
      he ▸ discriminant23QuadraticSubfield.fixingSubgroup.one_mem
    norm_num [he, hFix]
  · by_cases hFix : σ ^ n ∈ discriminant23QuadraticSubfield.fixingSubgroup <;>
      norm_num [he, hFix]

#print axioms discriminant23_rationalEulerLogCoeff_eq_trace
#print axioms discriminant23_rational_eulerLog_sum_eq_trace_sum
#print axioms discriminant23_rationalEulerLogCoeff_norm_le

end
end FieldTarget
