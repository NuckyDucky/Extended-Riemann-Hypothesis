import AbelShell
import Mathlib.NumberTheory.Chebyshev

/-! I remove all prime powers of exponent at least two from the shell and bound
their full numerical cost by the classical Chebyshev remainder. -/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture ArithmeticFunction Filter Asymptotics Finset

variable (K : Type*) [Field K] [NumberField K]

def primeShell (X : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊X⌋₊ with n.Prime, numberFieldMangoldt K n * tent X n) - Real.log 2 / 2

lemma tent_le {X : ℝ} (hX : 0 < X) (n : ℕ) : tent X n ≤ 2 / X := by
  unfold tent
  split
  · rename_i h
    have hc := inv_anti₀ (half_pos hX) h.le
    rw [inv_div] at hc
    exact (sub_le_self _ (inv_nonneg.mpr hX.le)).trans hc
  split
  · exact sub_le_self _ (by positivity)
  · positivity

lemma coeff_majorant (n : ℕ) :
    numberFieldMangoldt K n ≤ (Module.finrank ℚ K : ℝ) * vonMangoldt n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [numberFieldMangoldt_primePower K hp hk, vonMangoldt_apply_pow hk.ne',
      vonMangoldt_apply_prime hp]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast residueDegreeMass_le_finrank K hp k)
      (Real.log_nonneg (by exact_mod_cast hp.one_le))
  · simp [numberFieldMangoldt, vonMangoldt_apply, h]

theorem prime_correction {X : ℝ} (hX : 0 < X) :
    |shell K X - primeShell K X| ≤ (Module.finrank ℚ K : ℝ) * (2/X) *
      (Chebyshev.psi X - Chebyshev.theta X) := by
  have hset : Ioc 0 ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by ext; simp; omega
  unfold shell primeShell
  rw [sub_sub_sub_cancel_right, Chebyshev.psi_sub_theta_eq_sum_not_prime, hset,
    ← Real.norm_eq_abs]
  simp_rw [sum_filter, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  by_cases hp : n.Prime
  · simp [hp]
  simp only [hp, ↓reduceIte, not_false_eq_true, sub_zero, Real.norm_eq_abs]
  have hn' := tent_nonneg (mem_Icc.mp hn).1 ((Nat.le_floor_iff hX.le).mp (mem_Icc.mp hn).2)
  rw [abs_of_nonneg (mul_nonneg (coeff_bounds K n).1 hn'), mul_right_comm]
  exact mul_le_mul (coeff_majorant K n) (tent_le hX n) hn'
    ((coeff_bounds K n).1.trans (coeff_majorant K n))

/-- All higher powers together cost O(X^(-1/2)), with field dependence linear in the degree. -/
theorem prime_correction_bound :
    ∃ C ≥ (0 : ℝ), ∀ X > (0 : ℝ),
      |shell K X - primeShell K X| ≤
        ((Module.finrank ℚ K : ℝ) * (2*C)) * X^((1/2 : ℝ) - 1) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|, abs_nonneg _, fun X hX => (prime_correction K hX).trans ?_⟩
  have hb := (hC X).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg X))
  refine (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (Module.finrank ℚ K : ℝ) * (2/X))).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.rpow_sub_one hX.ne']
  ring

theorem shell_of_prime {θ : ℝ} (hθ : 1/2 ≤ θ)
    (h : primeShell K =O[atTop] (· ^ (θ - 1) : ℝ → ℝ)) :
    shell K =O[atTop] (· ^ (θ - 1) : ℝ → ℝ) := by
  obtain ⟨C,hC,hb⟩ := prime_correction_bound K
  obtain ⟨B,hh⟩ := isBigO_iff.mp h
  refine isBigO_iff.mpr ⟨(Module.finrank ℚ K : ℝ) * (2*C) + B, ?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with x hx hx1
  rw [add_mul]
  refine (norm_le_norm_sub_add _ (primeShell K x)).trans (add_le_add ?_ hx)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _)]
  exact (hb x (zero_lt_one.trans_le hx1)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity))

theorem rh_of_primeShell (h : ∀ ε : ℝ, 0 < ε →
    primeShell K =O[atTop] (· ^ ((1/2 + ε) - 1) : ℝ → ℝ)) : DedekindZetaRH K :=
  rh_of_shell K fun ε hε => shell_of_prime K (by linarith) (h ε hε)

#print axioms coeff_majorant
#print axioms prime_correction
#print axioms prime_correction_bound
#print axioms shell_of_prime
#print axioms rh_of_primeShell

end FieldTarget.Abel
