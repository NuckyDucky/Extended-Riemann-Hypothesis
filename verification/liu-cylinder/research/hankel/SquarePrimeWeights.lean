import SquarePrimeComparison

/-! Absolute bounds at all indices simultaneously from evaluation at z = 5/4.
The positivity used here is the positivity of the original exponential
coefficients, before taking the signed four-term difference. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open Complex Filter Topology NumberField Metric

def seed (t : ℝ) (z : ℂ) := Complex.exp (z*t)

theorem seed_analytic (t : ℝ) : AnalyticAt ℂ (seed t) 0 :=
  (analyticAt_id.mul analyticAt_const).cexp

theorem seed_deriv (t : ℝ) (j : ℕ) :
    iteratedDeriv j (seed t) = fun z => (t:ℂ)^j * seed t z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    have h := (((hasDerivAt_id' z).mul_const (t:ℂ)).cexp).const_mul ((t:ℂ)^j)
    unfold seed
    rw [h.deriv]
    ring

theorem seed_response (t : ℝ) (n r j : ℕ) :
    iteratedDeriv n (piece (seed t) r j) 0 = (t:ℂ)^j * response n r t := by
  induction n generalizing r j with
  | zero =>
    rw [iteratedDeriv_zero,piece,u_zero,w_zero,seed_deriv]
    simp [seed,response,mul_comm]
  | succ n ih =>
    rw [recurrence (seed_analytic t),ih,ih,response]
    push_cast
    ring

theorem seed_coeff (t : ℝ) (n : ℕ) :
    Newton.coeff (piece (seed t) 1 0) n = (coeffWeight n t:ℂ) := by
  rw [Newton.coeff,seed_response,coeffWeight]
  push_cast
  ring

theorem seed_ball (t : ℝ) :
    DifferentiableOn ℂ (piece (seed t) 1 0) (ball 0 2) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  have hr : 1/4 < ((9/4:ℂ)-z).re := by
    rw [sub_re,show (9/4:ℂ).re = 9/4 by norm_num]
    linarith [re_le_norm z]
  have h₁ : AnalyticAt ℂ rightPoint ((9/4:ℂ)-z) := by
    unfold rightPoint
    exact analyticAt_const.add (analyticAt_id.cpow analyticAt_const (Or.inl (by
      change 0 < ((9/4:ℂ)-z).re; linarith)))
  have h₂ : AnalyticAt ℂ u z := analyticAt_const.sub
    (h₁.comp (show AnalyticAt ℂ (fun x : ℂ => 9/4-x) z by fun_prop))
  have hn : 3-2*u z ≠ 0 := by
    intro e
    have he : rightPoint (9/4-z) = 1/2 := by
      unfold u at e
      linear_combination e/2
    have h := rightPoint_re hr
    rw [he] at h
    norm_num at h
  have h₃ : AnalyticAt ℂ w z :=
    (analyticAt_const.sub (analyticAt_const.mul h₂)).inv hn
  unfold piece
  simp only [pow_one,iteratedDeriv_zero]
  unfold seed
  exact (h₃.mul (h₂.mul analyticAt_const).cexp).differentiableAt.differentiableWithinAt

theorem generating (t : ℝ) :
    HasSum (fun n : ℕ => coeffWeight n t * (5/4)^n) (Real.exp (t/2)/2) := by
  have hu : u (5/4) = 1/2 := by
    rw [u,show (9/4:ℂ)-5/4 = 1 by norm_num,rightPoint,one_cpow]; ring
  have h := Newton.sum_on_ball (seed_ball t)
    (show (5/4:ℂ) ∈ ball 0 2 by rw [mem_ball,dist_zero_right,norm_div]; norm_num)
  have he : piece (seed t) 1 0 (5/4) = ((Real.exp (t/2)/2:ℝ):ℂ) := by
    rw [piece,iteratedDeriv_zero,seed,w,hu]
    push_cast
    rw [show (1/2:ℂ)*t=t/2 by ring]
    norm_num
    ring
  rw [he] at h
  apply Complex.hasSum_ofReal.mp
  refine h.congr_fun fun n => ?_
  rw [seed_coeff]; push_cast; rfl

theorem coeff_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ coeffWeight n t := by
  have h (k r : ℕ) : 0 ≤ response k r t := by
    induction k generalizing r with
    | zero => rw [response]; positivity
    | succ k ih =>
      rw [response]
      exact add_nonneg (mul_nonneg (by positivity) (ih _)) (mul_nonneg ht (ih _))
  exact div_nonneg (h n 1) (by positivity)

theorem coeff_bound {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    coeffWeight n t ≤ (4/5)^n * (Real.exp (t/2)/2) := by
  have h := (generating t).summable.le_tsum n
    (fun m _ => mul_nonneg (coeff_nonneg ht m) (by positivity))
  rw [(generating t).tsum_eq] at h
  rw [show (4/5:ℝ)=(5/4)⁻¹ by norm_num,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact h

theorem kernel_bound {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    |primeKernel m t| ≤ 5 * Real.exp (t/2) * (4/5)^m := by
  have h₁ := coeff_bound ht (m+1)
  have h₂ := coeff_bound ht (m+2)
  have h₃ := coeff_bound ht (m+3)
  simp only [pow_add] at h₁ h₂ h₃
  have h₀ : 0 ≤ Real.exp (t/2) * (4/5)^m := by positivity
  unfold primeKernel stencil
  exact abs_le.mpr ⟨by linarith only [h₀,h₁,h₃,coeff_nonneg ht m,coeff_nonneg ht (m+2)],
    by linarith only [h₀,h₂,coeff_bound ht m,coeff_nonneg ht (m+1),coeff_nonneg ht (m+3)]⟩

def size (N : ℕ) (p : ℕ → ℝ) := ∑ i ∈ Finset.range N, |p i| * (4/5)^i

theorem value_bound (N : ℕ) (p : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |primeValue N p t| ≤ 5 * Real.exp (t/2) * (size N p)^2 := by
  unfold primeValue reading size
  rw [sq, Finset.sum_mul_sum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (kernel_bound ht (i+j)) (abs_nonneg _)).trans
  rw [abs_mul,pow_add]
  exact le_of_eq (by ring)

#print axioms generating
#print axioms value_bound

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
