import GaussianSharpMangoldt

/-! The actual signed relative coefficient is the rational Mangoldt weight
times the historical relativeRampWeight formula. Do not import the broad
historical ramp closure merely to check this algebraic interface. The two
centering constants are explicit; their identification with the actual
Euler--Kronecker constants is a separate analytic obligation. -/
namespace FieldTarget
open NumberField Finset
open scoped ArithmeticFunction.vonMangoldt Classical
noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

theorem relative_mangoldt_residue_identity (n : ℕ) :
    numberFieldMangoldt L n-numberFieldMangoldt K n =
      Λ n * (if IsPrimePow n then
        (residueDegreeMass L n.minFac (Nat.log n.minFac n) : ℝ) -
        (residueDegreeMass K n.minFac (Nat.log n.minFac n) : ℝ)
      else 0) := by
  by_cases hn : IsPrimePow n
  · simp only [numberFieldMangoldt,ArithmeticFunction.vonMangoldt_apply,ite_eq_left hn]
    ring
  · simp [numberFieldMangoldt,hn]

/-- Exact relative Riesz normalization, including the sign of the additive
center. The finite set may be the historical floor cutoff range. -/
theorem relative_riesz_residue_identity (s : Finset ℕ) (x γK γL : ℝ) :
    ((∑ n ∈ s, numberFieldMangoldt L n * max (1/(n:ℝ)-1/x) 0) -
        Real.log x + 1 + γL) -
      ((∑ n ∈ s, numberFieldMangoldt K n * max (1/(n:ℝ)-1/x) 0) -
        Real.log x + 1 + γK) =
      (∑ n ∈ s, Λ n * (if IsPrimePow n then
        (residueDegreeMass L n.minFac (Nat.log n.minFac n) : ℝ) -
        (residueDegreeMass K n.minFac (Nat.log n.minFac n) : ℝ)
      else 0) * max (1/(n:ℝ)-1/x) 0) + γL - γK := by
  have h :
      (∑ n ∈ s, numberFieldMangoldt L n * max (1/(n:ℝ)-1/x) 0) -
      (∑ n ∈ s, numberFieldMangoldt K n * max (1/(n:ℝ)-1/x) 0) =
      ∑ n ∈ s, Λ n * (if IsPrimePow n then
        (residueDegreeMass L n.minFac (Nat.log n.minFac n) : ℝ) -
        (residueDegreeMass K n.minFac (Nat.log n.minFac n) : ℝ)
      else 0) * max (1/(n:ℝ)-1/x) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← sub_mul,relative_mangoldt_residue_identity K L n]
  linarith only [h]

end
end FieldTarget

#print axioms FieldTarget.relative_mangoldt_residue_identity
#print axioms FieldTarget.relative_riesz_residue_identity
