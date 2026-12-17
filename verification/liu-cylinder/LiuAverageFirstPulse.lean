import LiuAverageParityIntegral
import LiuAverageFactorial
import Mathlib.NumberTheory.Chebyshev

/-! Change just the first pulse of Liu's kernel. In the arithmetic
sum this change picks up precisely the top dyadic band, prime powers
included. The calculation is valid at the jump endpoints. -/
noncomputable section
namespace FieldTarget.LiuAverage
open ArithmeticFunction Finset Filter Topology MeasureTheory

def firstPulse (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x < Real.log 2 then (Real.exp (-x) : ℂ) / (Real.log 2:ℂ) else 0

def topBand (n : ℕ) := psi n - psi (n/2)

theorem firstPulse_at (x : ℝ) {d : ℕ} (hd : d ≠ 0) (hn : d ≤ ⌊Real.exp x⌋₊) :
    ((vonMangoldt d:ℂ) / d) * firstPulse (x - Real.log d) =
    (Real.exp (-x):ℂ) * ((vonMangoldt d:ℂ) -
      (if d ≤ ⌊Real.exp x⌋₊ / 2 then (vonMangoldt d:ℂ) else 0)) / (Real.log 2:ℂ) := by
  have hd' : (0:ℝ) < d := by positivity
  have hr : 0 ≤ x - Real.log d :=
    sub_nonneg.mpr ((Real.log_le_iff_le_exp hd').mpr ((Nat.le_floor_iff (by positivity)).mp hn))
  have ht : x - Real.log d < Real.log 2 ↔ ¬ d ≤ ⌊Real.exp x⌋₊ / 2 := by
    rw [sub_lt_iff_lt_add,← Real.log_mul (by norm_num) (by positivity),
      Real.lt_log_iff_exp_lt (by positivity),Nat.le_div_iff_mul_le (by decide : 0<2),
      Nat.le_floor_iff (by positivity),not_le,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  rw [firstPulse,if_congr (and_iff_right hr |>.trans ht) rfl rfl]
  by_cases h : d ≤ ⌊Real.exp x⌋₊ / 2
  · simp [h]
  rw [ite_eq_left h,ite_eq_right h,sub_zero,neg_sub,Real.exp_sub,Real.exp_log hd',
    Real.exp_neg,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_inv]
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp

theorem topBand_sum (n : ℕ) :
    (topBand n : ℂ) = ∑ d ∈ range (n+1), ((vonMangoldt d:ℂ) -
      (if d ≤ n/2 then (vonMangoldt d:ℂ) else 0)) := by
  rw [topBand,psi,psi,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_sum,
    sum_sub_distrib,← sum_filter]
  congr 2
  ext d
  simp only [mem_filter,mem_range]
  omega

theorem band_convolution (x : ℝ) :
    (∑ d ∈ range (⌊Real.exp x⌋₊+1), ((vonMangoldt d:ℂ) / d) * firstPulse (x-Real.log d)) =
    (Real.exp (-x):ℂ) * topBand ⌊Real.exp x⌋₊ / (Real.log 2:ℂ) := by
  rw [topBand_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro d hd
  by_cases h : d = 0
  · simp [h]
  exact firstPulse_at x h (Nat.le_of_lt_succ (mem_range.mp hd))

theorem first_change (c : ℂ) (x : ℝ) :
    (∑ d ∈ range (⌊Real.exp x⌋₊+1), ((vonMangoldt d:ℂ) / d) *
      (liuKernel (x-Real.log d) + c * firstPulse (x-Real.log d))) =
      (Real.exp (-x):ℂ) * ((Real.log (LiuParity.Q ⌊Real.exp x⌋₊) : ℂ)
        + c * topBand ⌊Real.exp x⌋₊) / (Real.log 2 : ℂ) := by
  simp_rw [mul_add, mul_left_comm ((vonMangoldt _:ℂ) / _) c]
  rw [sum_add_distrib, ← mul_sum, liu_convolution, band_convolution]
  ring

theorem psi_lcm (n : ℕ) :
    psi n = Real.log (Nat.lcmUpto n:ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto,Chebyshev.psi,Nat.floor_natCast,psi]
  symm
  apply sum_subset
  · intro x hx; simp only [mem_Ioc] at hx; exact mem_range.mpr (by omega)
  intro x hx h
  have : x = 0 := by simp only [mem_Ioc] at h; have := mem_range.mp hx; omega
  simp [this]

theorem topBand_lcm (n : ℕ) :
    topBand n = Real.log ((Nat.lcmUpto n:ℝ) / Nat.lcmUpto (n/2)) := by
  rw [topBand, psi_lcm, psi_lcm, Real.log_div (by exact_mod_cast Nat.lcmUpto_ne_zero n)
    (by exact_mod_cast Nat.lcmUpto_ne_zero (n/2))]

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.first_change
#print axioms FieldTarget.LiuAverage.topBand_lcm
