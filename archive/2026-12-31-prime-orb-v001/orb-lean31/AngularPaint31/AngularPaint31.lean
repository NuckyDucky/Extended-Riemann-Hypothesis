import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace PrimeOrb.AngularPaint31
open Complex Finset
open scoped Real
noncomputable section

def root (N : ℕ) := exp (((2*π/(N:ℝ):ℝ):ℂ)*I)
def pick (N : ℕ) (z : ℂ) : ℤ := -round (z.arg/(2*π/N))

theorem period (N : ℕ) (hN : 0 < N) : root N ^ N = 1 := by
  unfold root
  rw [← exp_natCast_mul]
  push_cast
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N:ℂ)*(2*π/N*I) = 2*π*I by field_simp,exp_two_pi_mul_I]

theorem angle (N : ℕ) (hN : 0 < N) (x : ℝ) :
    |x - (round (x/(2*π/N)):ℝ)*(2*π/N)| ≤ π/N := by
  let d := 2*π/N
  have hd : 0 < d := by unfold d; positivity
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x/d)) hd.le
  rw [show x - (round (x/(2*π/N)):ℝ)*(2*π/N) =
    (x/d - (round (x/d):ℝ))*d by rw [sub_mul,div_mul_cancel₀ _ hd.ne'],
    abs_mul,abs_of_pos hd]
  exact h.trans_eq (by unfold d; ring)

set_option maxHeartbeats 900000 in
theorem projection (N : ℕ) (hN : 0 < N) (z : ℂ) :
    Real.cos (π/N)*‖z‖ ≤ (root N ^ pick N z * z).re := by
  let d := 2*π/N
  let r := round (z.arg/d)
  let y := z.arg - (r:ℝ)*d
  have he : root N ^ pick N z * z = (‖z‖:ℂ) * exp ((y:ℂ)*I) := by
    calc
      _ = root N ^ pick N z * ((‖z‖:ℂ)*exp ((z.arg:ℂ)*I)) := by rw [norm_mul_exp_arg_mul_I]
      _ = _ := by
        change exp ((d:ℂ)*I) ^ (-r) * _ = _
        rw [← exp_intCast_mul,mul_left_comm,← exp_add]
        unfold y
        push_cast
        ring_nf
  have h : |y| ≤ π/N := angle N hN z.arg
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : π/N ≤ π := div_le_self Real.pi_pos.le h₁
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp h
  rw [Real.cos_abs] at hc
  rw [he,re_ofReal_mul]
  have hr : (exp ((y:ℂ)*I)).re = Real.cos y := by simp [exp_mul_I,← ofReal_cos]
  rw [hr,mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg z)

variable {ι : Type*}
theorem weighted (N : ℕ) (hN : 0 < N) (v : ι → ℂ) (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Real.cos (π/N)*(∑ i ∈ s, c i * ‖v i‖) ≤
      (∑ i ∈ s, (c i:ℂ) * (root N ^ pick N (v i) * v i)).re := by
  rw [mul_sum,Complex.re_sum]
  refine sum_le_sum fun i hi => ?_
  rw [re_ofReal_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (projection N hN _) (hc i hi)

theorem squared (N : ℕ) (hN : 2 ≤ N) (v : ι → ℂ) (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Real.cos (π/N)^2*(∑ i ∈ s, c i * ‖v i‖)^2 ≤
      ‖∑ i ∈ s, (c i:ℂ) * (root N ^ pick N (v i) * v i)‖^2 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 ≤ Real.cos (π/N) := Real.cos_nonneg_of_mem_Icc
    ⟨le_trans (by have := Real.pi_pos; linarith : -(π/2) ≤ 0) (by positivity),
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hp (sum_nonneg fun i hi =>
    mul_nonneg (hc i hi) (norm_nonneg _)))
    ((weighted N (by omega) v s c hc).trans (re_le_norm _)) _

def j := exp ((π:ℂ)/3*I)

theorem sixth : root 6 = j := by
  unfold root j
  push_cast
  ring_nf

theorem twelfth : root 12 = I / j := by
  unfold root j
  rw [show I / exp ((π:ℂ)/3*I) = exp ((π:ℂ)/2*I) / exp ((π:ℂ)/3*I) by
    rw [exp_pi_div_two_mul_I],← exp_sub]
  push_cast
  ring_nf

theorem six (v : ι → ℂ) : ∃ k : ι → ℤ, ∀ s : Finset ι, ∀ c : ι → ℝ,
    (∀ i ∈ s, 0 ≤ c i) →
    3/4*(∑ i ∈ s, c i * ‖v i‖)^2 ≤ ‖∑ i ∈ s, (c i:ℂ) * (j ^ k i * v i)‖^2 := by
  refine ⟨fun i => pick 6 (v i), fun s c hc => ?_⟩
  have hh := squared 6 (by decide) v s c hc
  rw [show ((6:ℕ):ℝ)=6 by norm_num,Real.sq_cos_pi_div_six] at hh
  simpa only [sixth] using hh

theorem twelve (v : ι → ℂ) : ∃ k : ι → ℤ, ∀ s : Finset ι, ∀ c : ι → ℝ,
    (∀ i ∈ s, 0 ≤ c i) →
    (2+Real.sqrt 3)/4*(∑ i ∈ s, c i * ‖v i‖)^2 ≤
      ‖∑ i ∈ s, (c i:ℂ) * ((I/j) ^ k i * v i)‖^2 := by
  refine ⟨fun i => pick 12 (v i), fun s c hc => ?_⟩
  have he := Real.cos_two_mul (π/12)
  rw [show 2*(π/12)=π/6 by ring,Real.cos_pi_div_six] at he
  have he' : Real.cos (π/12)^2 = (2+Real.sqrt 3)/4 := by linarith
  simpa [twelfth,he'] using squared 12 (by decide) v s c hc
#print axioms period
#print axioms angle
#print axioms projection
#print axioms weighted
#print axioms squared
#print axioms sixth
#print axioms twelfth
#print axioms six
#print axioms twelve
end
end PrimeOrb.AngularPaint31
