import GaussianAllFieldDegree

/-! Strengthen the existing actual degree majorant to the rational von
Mangoldt majorant, and retain the asymmetry of signed relative coefficients.
No arithmetic cancellation hypothesis is used. -/
namespace FieldTarget
open NumberField
open scoped ArithmeticFunction.vonMangoldt Classical
noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

theorem numberFieldMangoldt_rational_majorant (n : ℕ) :
    0 ≤ numberFieldMangoldt K n ∧
      numberFieldMangoldt K n ≤ (Module.finrank ℚ K : ℝ) * Λ n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hPow : IsPrimePow (p^k) := (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
    rw [ArithmeticFunction.vonMangoldt_apply,ite_eq_left hPow,hp.pow_minFac hk.ne']
    exact numberFieldMangoldt_primePower_degree_bound K p hp k hk
  · rw [numberFieldMangoldt_off_primePowers K hn]
    simp [ArithmeticFunction.vonMangoldt_apply,hn]

/-- The upper bound costs only the degree of L and the lower bound only
the degree of K. An absolute sum of the two degrees is unnecessary. -/
theorem relative_mangoldt_signed_bounds (n : ℕ) :
    -((Module.finrank ℚ K : ℝ)*Λ n) ≤
        numberFieldMangoldt L n-numberFieldMangoldt K n ∧
      numberFieldMangoldt L n-numberFieldMangoldt K n ≤
        (Module.finrank ℚ L : ℝ)*Λ n := by
  obtain ⟨hK0,hK1⟩ := numberFieldMangoldt_rational_majorant K n
  obtain ⟨hL0,hL1⟩ := numberFieldMangoldt_rational_majorant L n
  exact ⟨by linarith only [hK1,hL0],by linarith only [hL1,hK0]⟩

/-- The actual centered prime score has a degree-independent upper bound.
Large negative prime weights never enlarge a signed upper tail. -/
theorem allFieldGaussianCoeff_le_one (n : ℕ) :
    allFieldGaussianCoeff K n ≤ 1 := by
  by_cases hn : n = 0
  · simp [allFieldGaussianCoeff,hn]
  · rw [allFieldGaussianCoeff,ite_eq_right hn,GaussianCenteredHistoric.centeredDedekindPrimeScore]
    by_cases hp : n.Prime
    · rw [ite_eq_left hp]
      linarith only [(numberFieldMangoldt_rational_majorant K n).1]
    · simp [hp]

end
end FieldTarget

#print axioms FieldTarget.numberFieldMangoldt_rational_majorant
#print axioms FieldTarget.relative_mangoldt_signed_bounds
#print axioms FieldTarget.allFieldGaussianCoeff_le_one
