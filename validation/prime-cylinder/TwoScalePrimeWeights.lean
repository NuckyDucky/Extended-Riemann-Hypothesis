import New.Endgame.PrimeError
import Discriminant23CutoffTelescope

/-! The weighted cutoff appearing in Grant's two-scale endgame and in the
discriminant −23 cubic gcd calculation, with the signed coefficient difference retained. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open Finset FieldTarget Filter RampPrimeWindow
open private classPrimeWeight classPrimeWeight_coeff from Discriminant23ContourWindow

noncomputable section

/-- A weight at integer n contributes only below the cutoff. -/
def reciprocalRamp (W : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ range (⌊x⌋₊ + 1), W n * max (1 / (n : ℝ) - 1 / x) 0

/-- Grant's finite sum with its original character, prime powers and centering. -/
theorem primeError_eq_reciprocalRamp (d M : ℕ) [Fact d.Prime] [NeZero M] {x : ℝ}
    (hx : 0 < x) :
    primeError d M x = reciprocalRamp (lambdaClass d M) x -
      Real.log x / M.totient - (logDerivMean d M 1).re := by
  let A := ⌊x⌋₊ + 1
  have hxA : x < (A : ℝ) := by simpa [A] using Nat.lt_floor_add_one x
  have hA : 0 < (A : ℝ) := hx.trans hxA
  rw [primeError_eq_sum A hx hxA.le, reciprocalRamp]
  congr 2
  let f (n : ℕ) := lambdaClass d M n * max (1 / (n : ℝ) - 1 / x) 0
  have scaled (n : ℕ) : lambdaClass d M n * ((A : ℝ) / n - A / x)⁺ / A = f n := by
    have hxmul : (A : ℝ) / n - A / x = A * (1 / (n : ℝ) - 1 / x) := by ring
    rw [hxmul]
    change _ * max _ 0 / _ = lambdaClass d M n * max (1 / (n : ℝ) - 1 / x) 0
    by_cases h : 0 ≤ 1 / (n : ℝ) - 1 / x
    · rw [max_eq_left (mul_nonneg hA.le h), max_eq_left h]
      field_simp [hA.ne']
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_ge h)),
        max_eq_right (le_of_not_ge h)]
      simp
  simp_rw [scaled]
  have hleft : Icc 1 A = insert A (Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert, A]
    omega
  have hright : range (⌊x⌋₊ + 1) = insert 0 (Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hlast : f A = 0 := by
    change lambdaClass d M A * max (1 / (A : ℝ) - 1 / x) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hx hxA.le)), mul_zero]
  have hfirst : f 0 = 0 := by simp [f, hx.le]
  change (∑ n ∈ Icc 1 A, f n) = ∑ n ∈ range (⌊x⌋₊ + 1), f n
  rw [hleft, hright, sum_insert (by simp [A]), sum_insert (by simp), hlast, hfirst]

/-- The same cutoff with the signed prime-only coefficients of the actual sextic. -/
theorem classCutoff_eq_reciprocalRamp {x : ℝ} (hx : 0 < x) :
    classPrimeCutoffPotential x = -2 * reciprocalRamp discriminant23PrimeLogWeight x := by
  rw [classPrimeCutoffPotential, normalizedCenteredRamp_eq_sum _ _ hx, sub_zero, reciprocalRamp]
  simp only [classPrimeWeight_coeff]

private theorem ramp_linear_difference (W Z : ℕ → ℝ) (a b x : ℝ) :
    reciprocalRamp (fun n ↦ a * W n - b * Z n) x =
      a * reciprocalRamp W x - b * reciprocalRamp Z x := by
  simp only [reciprocalRamp, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

/-- The difference of the two original cutoffs splits exactly into Grant's
centered change and the same cutoff applied to the remaining coefficients. -/
theorem sextic_drop_from_primeError (d M : ℕ) [Fact d.Prime] [NeZero M] (a : ℝ)
    {x : ℝ} (hx : 0 < x) :
    let residual := fun n ↦ 2 * discriminant23PrimeLogWeight n - a * lambdaClass d M n
    classPrimeCutoffPotential x - classPrimeCutoffPotential (2*x) =
      a * (primeError d M (2*x) - primeError d M x + Real.log 2 / M.totient) +
      (reciprocalRamp residual (2*x) - reciprocalRamp residual x) := by
  dsimp only
  rw [classCutoff_eq_reciprocalRamp hx, classCutoff_eq_reciprocalRamp (by positivity),
      primeError_eq_reciprocalRamp d M hx, primeError_eq_reciprocalRamp d M (by positivity),
      Real.log_mul (by norm_num) hx.ne', ramp_linear_difference, ramp_linear_difference]
  ring

/-- The part of the sextic drop left after taking Grant's centered reading at
the larger endpoint. It includes the centering at the smaller endpoint. -/
def complementaryChange (d M : ℕ) [Fact d.Prime] [NeZero M] (x : ℝ) : ℝ :=
  let W := fun n ↦ 2 * discriminant23PrimeLogWeight n - lambdaClass d M n
  reciprocalRamp W (2*x) - reciprocalRamp W x + Real.log 2 / M.totient - primeError d M x

theorem class_drop_eq_endpoint_add_complement (d M : ℕ) [Fact d.Prime] [NeZero M]
    {x : ℝ} (hx : 0 < x) :
    classPrimeCutoffPotential x - classPrimeCutoffPotential (2*x) =
      primeError d M (2*x) + complementaryChange d M x := by
  have eqn := sextic_drop_from_primeError d M 1 hx
  simp only [one_mul] at eqn
  unfold complementaryChange
  linarith only [eqn]

/-- Specialize the published sharp right-hand side at its upper endpoint
x = 2 exp u. The rapidly decreasing tail is absorbed even at the smallest
geometric exponent under consideration. -/
theorem sharp_error_at_doubled_cutoff {R : ℝ → ℝ} {B r : ℝ} (hB : 0 ≤ B)
    (hr : -(10^6 : ℝ) ≤ r)
    (h : ∀ᶠ x in Filter.atTop, R x ≤ B * x^r + x^(-(10^6 : ℝ))) :
    ∃ A > 0, ∃ t : ℝ, ∀ u ≥ t, R (2 * Real.exp u) ≤ A * Real.exp (r*u) := by
  obtain ⟨x₀, h₀⟩ := Filter.eventually_atTop.1 h
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
    (Real.tendsto_exp_atTop.eventually_ge_atTop (max x₀ 1))
  refine ⟨(B+1)*(2:ℝ)^r, by positivity, t, fun u hu ↦ ?_⟩
  have hx := ht u hu
  have he : Real.exp u ≤ 2*Real.exp u := by linarith [Real.exp_pos u]
  have hy := h₀ _ (((le_max_left x₀ 1).trans hx).trans he)
  have tail := Real.rpow_le_rpow_of_exponent_le (((le_max_right x₀ 1).trans hx).trans he) hr
  calc
    _ ≤ (B+1)*(2*Real.exp u)^r := by linarith only [hy, tail]
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.exp_pos u).le, ← Real.exp_mul,
        mul_comm u r]
      ring

end

#print axioms primeError_eq_sum
#print axioms primeError_eq_reciprocalRamp
#print axioms classCutoff_eq_reciprocalRamp
#print axioms sextic_drop_from_primeError
#print axioms class_drop_eq_endpoint_add_complement
#print axioms sharp_error_at_doubled_cutoff
end SuperZetaResearch.Discriminant23SplitMass
