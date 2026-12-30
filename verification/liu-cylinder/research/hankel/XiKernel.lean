import XiWeighted
import XiTent
noncomputable section
namespace XiTail
open MeasureTheory Set Filter
set_option maxHeartbeats 900000

theorem signedSeries (g : ℝ → ℝ) (hm : Measurable g)
    {C : ℝ} (hC : ∀ u, 0 ≤ u → |g u| ≤ C*Real.exp (2*u))
    {a : ℝ} (ha : 1000 ≤ a) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (moment g a n:ℂ)*z^n)
      (∫ u : ℝ in Ioi 0, (g u : ℂ)* Complex.exp (-(((a:ℂ)-z)*u))) := by
  let t := fun (n : ℕ) (u : ℝ) => |g u| * W n a u * ‖z‖^n
  have tsum (u : ℝ) : HasSum (fun n => t n u) (|g u| * Real.exp (-((a-‖z‖)*u))) := by
    have e := (NormedSpace.expSeries_div_hasSum_exp (u*‖z‖)).mul_left
      (|g u| * Real.exp (-(a*u)))
    rw [← Real.exp_eq_exp_ℝ,mul_assoc,← Real.exp_add,
        show -(a*u)+u*‖z‖ = -((a-‖z‖)*u) by ring] at e
    refine e.congr_fun (fun n => ?_)
    simp only [t,W,mul_pow]
    ring
  refine HasSum.congr_fun (hasSum_integral_of_dominated_convergence
    (F:=fun n (u : ℝ) => (↑(g u * W n a u):ℂ)*z^n) t ?_ ?_ ?_ ?_ ?_) ?_
  · intro n
    unfold W
    fun_prop
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := hu
    have e : 0 ≤ W n a u := by unfold W; positivity
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e,t,le_refl]
  · exact Eventually.of_forall (fun u => (tsum u).summable)
  · simp_rw [fun u => (tsum u).tsum_eq]
    have hv := (integrableOn_exp_mul_Ioi (a:=2-(a-‖z‖)) (by linarith) 0).const_mul C
    refine hv.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_abs]
    have e := mul_le_mul_of_nonneg_right (hC u (le_of_lt hu)) (Real.exp_pos (-((a-‖z‖)*u))).le
    rw [mul_assoc,← Real.exp_add,show 2*u+ -((a-‖z‖)*u)=(2-(a-‖z‖))*u by ring] at e
    exact e
  · refine Eventually.of_forall (fun u => ?_)
    have e := (NormedSpace.expSeries_div_hasSum_exp ((u:ℂ)*z)).mul_left
      ((g u:ℂ) * Complex.exp (-((a:ℂ)*u)))
    rw [← Complex.exp_eq_exp_ℂ,mul_assoc,← Complex.exp_add,
        show -((a:ℂ)*u)+u*z = -(((a:ℂ)-z)*u) by ring] at e
    refine e.congr_fun (fun n => ?_)
    simp only [W,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_exp,Complex.ofReal_neg,mul_pow]
    ring
  · intro n
    rw [integral_mul_const,integral_complex_ofReal]
    rfl

#print axioms signedSeries
end XiTail

namespace XiTent
open FieldTarget FieldTarget.NewtonReview NumberField XiTail Filter Topology

def φ (s : ℂ) := 1 - Complex.exp (-s * (Real.log 2 : ℝ))
def factor := dslope φ 0
def kernel (s : ℂ) := factor s * factor (1-s)

theorem regular (s : ℂ) : AnalyticAt ℂ kernel s := by
  have h (x : ℂ) : AnalyticAt ℂ factor x :=
    ((show Differentiable ℂ φ by unfold φ; fun_prop).analyticAt x).dslope 0
  exact (h s).mul ((h (1-s)).comp (f:=fun z : ℂ => 1-z) (analyticAt_const.sub analyticAt_id))

theorem factor_eq {s : ℂ} (h : s ≠ 0) : factor s = φ s / s := by
  unfold factor
  rw [dslope_of_ne _ h,slope_def_field]
  simp [φ]

theorem kernel_eq {s : ℂ} (h : s ≠ 0) (h' : s ≠ 1) : kernel s = L s := by
  unfold kernel L
  rw [factor_eq h,factor_eq (sub_ne_zero.mpr h'.symm),div_mul_div_comm]
  simp [φ]

theorem one : kernel 1 = (c:ℂ) := by
  have d := (((hasDerivAt_id' (0:ℂ)).neg.mul_const (Real.log 2 : ℂ)).cexp).const_sub 1
  have h0 : factor 0 = (Real.log 2:ℂ) := by
    rw [factor,dslope_same,show deriv φ 0 = _ from d.deriv]
    simp
  rw [kernel,sub_self,h0,factor_eq one_ne_zero,φ,neg_mul,one_mul,Complex.exp_neg,
    ← Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<2)]
  unfold c
  push_cast
  ring

theorem fne {s : ℂ} (h : 0 < s.re) : factor s ≠ 0 := by
  rw [factor_eq (by intro e; simp [e] at h)]
  apply div_ne_zero _ (by intro e; simp [e] at h)
  apply sub_ne_zero.mpr
  have ht : ‖Complex.exp (-s * (Real.log 2 : ℝ))‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos h) (Real.log_pos (by norm_num))
  intro he
  rw [← he,norm_one] at ht
  exact lt_irrefl _ ht

theorem freal {r : ℝ} (h : 0 < r) : ∃ x : ℝ, 0 ≤ x ∧ factor r = (x:ℂ) := by
  refine ⟨(1-Real.exp (-r*Real.log 2))/r,div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.log_nonneg (by norm_num))))) h.le,?_⟩
  rw [factor_eq (by exact_mod_cast h.ne'),φ]
  push_cast
  rfl

def weight : Weighted.Weight where
  L := kernel
  regular := regular
  nonzero s h h' := mul_ne_zero (fne h) (fne (by simp; linarith : 0 < (1-s).re))
  real s h h' hi := by
    obtain ⟨x,hx,ex⟩ := freal h
    obtain ⟨y,hy,ey⟩ := freal (sub_pos.mpr h')
    have eq : (s.re:ℂ) = s := by apply Complex.ext <;> simp [hi]
    rw [eq] at ex
    rw [Complex.ofReal_sub,Complex.ofReal_one,eq] at ey
    rw [kernel,ex,ey,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg hx hy

def rest (s : ℂ) := -dslope kernel 1 s
theorem analytic_rest (s : ℂ) : AnalyticAt ℂ rest s := ((regular s).dslope 1).neg

variable (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ}
theorem series (hF : Differentiable ℂ F)
    (he : ∀ z : ℂ, 1 < z.re → F z = (z-1)*dedekindZeta K z)
    (hm : Measurable (Z K)) {C : ℝ} (hg : ∀ u, 0 ≤ u → |Z K u| ≤ C*Real.exp (2*u))
    {a : ℝ} (ha : 1000 ≤ a) :
    Weighted.Series weight F rest a (fun n => (moment (Z K) a n : ℂ)) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hs : 3 < ((a:ℂ)-z).re := by
    simp only [Complex.sub_re,Complex.ofReal_re]
    linarith [Complex.re_le_norm z]
  have h := signedSeries (Z K) hm hg ha hz
  rw [transform K hs] at h
  have hn : (a:ℂ)-z ≠ 1 := by intro e; rw [e] at hs; norm_num at hs
  have hn₀ : (a:ℂ)-z ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  have hp := Newton.pole_removed K hF he (show 1 < ((a:ℂ)-z).re by linarith)
  have hid : kernel (a-z) * logDeriv F (a-z) + rest (a-z) =
      L (a-z) * logDeriv (dedekindZeta K) (a-z) + (c:ℂ)/(a-z-1) := by
    rw [rest,dslope_of_ne _ hn,slope_def_field,one,kernel_eq hn₀ hn,
      show logDeriv (dedekindZeta K) (a-z) =
        -(-logDeriv F (a-z) + 1/(a-z-1)) by rw [← sub_eq_iff_eq_add.mp hp.symm, neg_neg]]
    ring
  rw [← hid] at h
  exact h

#print axioms one
#print axioms weight
#print axioms series
end XiTent
end
