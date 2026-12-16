import OddTaylorTrace
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.LogDeriv

/-! A one-sided Newton estimate for a holomorphic function and its reciprocal.
Reuse the factorial cancellation from the Super Zeta determinant. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Filter Topology Finset Metric
open scoped ComplexOrder

def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

@[simp] theorem coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]

theorem raw_coeff (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * coeff f n := by
  rw [coeff,mul_inv_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem coeff_eq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    coeff f n = coeff g n := by rw [coeff,coeff,h.iteratedDeriv_eq n]

theorem coeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (f * g) n = ∑ k ∈ range (n+1), coeff f k * coeff g (n-k) := by
  apply mul_left_cancel₀ (show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  rw [← raw_coeff,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [raw_coeff f,raw_coeff g]
  exact SuperZeta.Moments.binomial_cancel (Nat.le_of_lt_succ (mem_range.mp hk)) _ _

theorem coeff_deriv (f : ℂ → ℂ) (n : ℕ) :
    coeff (deriv f) n = ((n:ℂ)+1) * coeff f (n+1) := by
  rw [coeff,coeff,← iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem sum_on_ball {f : ℂ → ℂ} {R : ℝ} (h : DifferentiableOn ℂ f (ball 0 R))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    HasSum (fun n => coeff f n * z^n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball h hz).congr_fun fun n => ?_
  simp only [smul_eq_mul,sub_zero,coeff]
  ring

theorem norm_re {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  have e : z = (z.re:ℂ) := eq_re_of_ofReal_le h
  calc
    _ = ‖(z.re:ℂ)‖ := congrArg norm e
    _ = z.re := Complex.norm_of_nonneg (Complex.nonneg_iff.mp h).1

theorem inverse_deriv {G L : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (h₀ : G 0 = 1)
    (he : deriv G =ᶠ[𝓝 0] G * L) :
    deriv G⁻¹ =ᶠ[𝓝 0] -(G⁻¹ * L) := by
  filter_upwards [hG.eventually_analyticAt,he,hG.continuousAt.eventually_ne
    (show G 0 ≠ 0 by rw [h₀]; exact one_ne_zero)] with z hd h hne
  change deriv G⁻¹ z = -((G z)⁻¹ * L z)
  rw [(hd.differentiableAt.hasDerivAt.inv hne).deriv,h,Pi.mul_apply]
  field_simp

/-- Newton's two triangular systems have the same kernel and opposite signs.
An entrywise nonnegative logarithmic derivative controls both simultaneously. -/
theorem mirror {G L : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hL : AnalyticAt ℂ L 0)
    (h₀ : G 0 = 1) (he : deriv G =ᶠ[𝓝 0] G * L)
    (hp : ∀ n, 0 ≤ coeff L n) (n : ℕ) :
    0 ≤ coeff G n ∧ ‖coeff G⁻¹ n‖ ≤ ‖coeff G n‖ := by
  have hi := inverse_deriv hG h₀ he
  have hgi : AnalyticAt ℂ G⁻¹ 0 :=
    hG.inv (show G 0 ≠ 0 by rw [h₀]; exact one_ne_zero)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [h₀]
    | succ n =>
      have a := coeff_eq he n
      have b := coeff_eq hi n
      rw [coeff_deriv,coeff_mul hG hL] at a
      have neg : coeff (-(G⁻¹ * L)) n = -coeff (G⁻¹ * L) n := by
        rw [coeff,coeff,iteratedDeriv_neg,mul_neg]
      rw [coeff_deriv,neg,coeff_mul hgi hL] at b
      have pos : 0 ≤ ∑ k ∈ range (n+1), coeff G k * coeff L (n-k) :=
        sum_nonneg fun k hk => mul_nonneg (ih k (mem_range.mp hk)).1 (hp _)
      have hn : 0 < (n:ℂ)+1 := by positivity
      constructor
      · have hi' : 0 ≤ ((((n:ℝ)+1)⁻¹ : ℝ) : ℂ) := by
          exact_mod_cast (show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity)
        push_cast at hi'
        have h := mul_nonneg hi' pos
        rwa [← a,inv_mul_cancel_left₀ hn.ne'] at h
      · apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn.ne')
        rw [← norm_mul,← norm_mul,a,b,norm_neg,norm_re pos,re_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        have hk' := ih k (mem_range.mp hk)
        rw [← norm_re (mul_nonneg hk'.1 (hp _)),norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right hk'.2 (norm_nonneg _)

/-- No choice of logarithm is required. The reciprocal series converges
on the full disk because the original series dominates its coefficients. -/
theorem nonzero {G L : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hG : DifferentiableOn ℂ G (ball 0 R)) (hL : AnalyticAt ℂ L 0)
    (h₀ : G 0 = 1) (he : deriv G =ᶠ[𝓝 0] G * L)
    (hp : ∀ n, 0 ≤ coeff L n) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    G z ≠ 0 := by
  have hg := hG.analyticAt (ball_mem_nhds _ hR)
  have hn : G 0 ≠ 0 := by rw [h₀]; exact one_ne_zero
  have hi : AnalyticAt ℂ G⁻¹ 0 := hg.inv hn
  have hc : G * G⁻¹ =ᶠ[𝓝 0] fun _ => (1:ℂ) := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with w hw
    exact mul_inv_cancel₀ hw
  have hs := sum_on_ball hG hz
  have ht : Summable fun n => ‖coeff G⁻¹ n * z^n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs.summable.norm
    intro n
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mirror hg hL h₀ he hp n).2 (norm_nonneg _)
  have hu : G z * (∑' n, coeff G⁻¹ n * z^n) = 1 := by
    rw [← hs.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs.summable.norm ht]
    refine Eq.trans ?_ (sum_on_ball (f:=fun _ => (1:ℂ)) (differentiableOn_const _) hz).tsum_eq
    refine tsum_congr fun n => ?_
    rw [← coeff_eq hc n,coeff_mul hg hi,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hk']
  intro hb
  rw [hb,zero_mul] at hu
  exact zero_ne_one hu

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.mirror
#print axioms FieldTarget.Newton.nonzero
