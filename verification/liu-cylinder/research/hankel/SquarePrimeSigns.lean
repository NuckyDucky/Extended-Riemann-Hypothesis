import SquarePrimeComparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The prime side of the fresh reading has both signs. In particular a
cutoff depending only on the degree cannot make the sign uniform over all
polynomials of degree one. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open NumberField IsDedekindDomain DedekindZetaZeroFree.Odlyzko

theorem kernel_zero (t : ℝ) :
    primeKernel 0 t = (106 - 327*t + 162*t^2 - 18*t^3)/972 := by
  norm_num [primeKernel, stencil, coeffWeight, Nat.factorial, response]
  ring

theorem kernel_one (t : ℝ) :
    primeKernel 1 t = 29/4374 + 29/2916*t - 77/1944*t^2 + 4/243*t^3 - 1/648*t^4 := by
  norm_num [primeKernel, stencil, coeffWeight, Nat.factorial, response]
  ring

theorem kernel_two (t : ℝ) :
    primeKernel 2 t =
      19/19683 + 19/13122*t - 5/4374*t^2 - 49/17496*t^3 + 7/5832*t^4 - 1/9720*t^5 := by
  norm_num [primeKernel, stencil, coeffWeight, Nat.factorial, response]
  ring

theorem power_512 : 0 < primeKernel 0 (Real.log 512) := by
  rw [kernel_zero,show (512:ℝ) = 2^9 by norm_num,Real.log_pow]
  have h₁ : 6 ≤ 9*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ : 9*Real.log 2 ≤ 6239/1000 := by linarith [Real.log_two_lt_d9]
  have hmt := pow_le_pow_left₀ (sub_nonneg.mpr h₁)
    (sub_le_sub_right h₂ 6) 3
  have hmq := pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_sub_right h₂ 6) 2
  push_cast
  linarith only [h₂,hmt,hmq]

def linear (t : ℝ) (i : ℕ) : ℝ := if i = 0 then t else -15

theorem linear_value (t : ℝ) :
    primeValue 2 (linear t) t = t^2 * primeKernel 0 t - 30*t * primeKernel 1 t +
      225 * primeKernel 2 t := by
  simp [primeValue,reading,Finset.sum_range_succ,linear]
  ring

theorem linear_sign {t : ℝ} (ht : 10 ≤ t) : 0 < primeValue 2 (linear t) t := by
  rw [linear_value,kernel_zero,kernel_one,kernel_two]
  have he : t^2 * ((106 - 327*t + 162*t^2 - 18*t^3)/972) -
      30*t*(29/4374 + 29/2916*t - 77/1944*t^2 + 4/243*t^3 - 1/648*t^4) +
      225*(19/19683 + 19/13122*t - 5/4374*t^2 - 49/17496*t^3 + 7/5832*t^4 - 1/9720*t^5) =
      154225/2187 + 44320/729*(t-10) + 17731/972*(t-10)^2 +
        4991/1944*(t-10)^3 + 113/648*(t-10)^4 + 1/216*(t-10)^5 := by ring
  rw [he]
  have hy : 0 ≤ t-10 := by linarith
  positivity

theorem constant_sign {t : ℝ} (ht : 10 ≤ t) : primeValue 1 (fun _ => 1) t < 0 := by
  simp only [primeValue,reading,Finset.range_one,Finset.sum_singleton,one_mul,Nat.zero_add,
    kernel_zero]
  have he : (106 - 327*t + 162*t^2 - 18*t^3)/972 =
      -(4964 + 2487*(t-10) + 378*(t-10)^2 + 18*(t-10)^3)/972 := by ring
  rw [he]
  have hy : 0 ≤ t-10 := by linarith
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)

variable (K : Type) [Field K] [NumberField K]

theorem mass_strict (v : Newton.Powers K) : 0 < Newton.mass K 2 v :=
  mul_pos (Real.log_pos (by exact_mod_cast one_lt_primeIdealNorm K v.1)) (Real.exp_pos _)

theorem rate_large (P : HeightOneSpectrum (𝓞 K)) (R : ℝ) :
    ∃ m : ℕ, R < Newton.rate K (P,m) := by
  have hP : 0 < Real.log (primeIdealNorm K P) :=
    Real.log_pos (by exact_mod_cast one_lt_primeIdealNorm K P)
  obtain ⟨m,hm⟩ := exists_nat_gt (R / Real.log (primeIdealNorm K P))
  refine ⟨m,?_⟩
  change R < ((m:ℝ)+1)*Real.log (primeIdealNorm K P)
  exact (div_lt_iff₀ hP).mp (by linarith only [hm])

/-- The minus sign is the one in prime_balance. Both polynomials are
tested at precisely the same prime ideal power. -/
theorem both_signs_far (P : HeightOneSpectrum (𝓞 K)) (R : ℝ) :
    ∃ m : ℕ, let v : Newton.Powers K := (P,m)
             let t := Newton.rate K v
             R < t ∧
             0 < -(Newton.mass K 2 v * primeValue 1 (fun _ => 1) t) ∧
             -(Newton.mass K 2 v * primeValue 2 (linear t) t) < 0 := by
  obtain ⟨m,hm⟩ := rate_large K P (max R 10)
  have h := (le_max_right R 10).trans hm.le
  have hv := mass_strict K (P,m)
  exact ⟨m,(le_max_left R 10).trans_lt hm,
    neg_pos.mpr (mul_neg_of_pos_of_neg hv (constant_sign h)),
    neg_neg_of_pos (mul_pos hv (linear_sign h))⟩

#print axioms power_512
#print axioms both_signs_far

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
