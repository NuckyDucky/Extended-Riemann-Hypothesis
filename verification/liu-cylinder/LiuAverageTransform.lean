import LiuAverage
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
The Gaussian on a vertical line. The parameter v is the variance.
All normalizations here match LiuPrime.gaussian.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open MeasureTheory Real LiuPrime
open Complex hiding exp log
open scoped ComplexConjugate

def point (a t : ℝ) : ℂ := a + t * I

def W (u v : ℝ) (z : ℂ) : ℂ := Complex.exp (u*z + v/2*z^2)

theorem norm_W (u v a t : ℝ) :
    ‖W u v (point a t)‖ = exp (u*a + v/2*(a^2-t^2)) := by
  rw [W,Complex.norm_exp]
  simp only [point, pow_two, Complex.add_re, Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im, I_re, I_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  ring_nf

theorem W_integrable (u a : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun t => W u v (point a t)) := by
  rw [← integrable_norm_iff (by unfold W point; fun_prop)]
  have h (t : ℝ) : ‖W u v (point a t)‖ = exp (u*a+v/2*a^2)*exp (-(v/2)*t^2) := by
    rw [norm_W, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < v/2)).const_mul _

theorem W_shift (u v a t y : ℝ) :
    W u v (point a t) * Complex.exp (-point a t * y) = W (u-y) v (point a t) := by
  rw [W,W,← Complex.exp_add,Complex.ofReal_sub]
  ring_nf

theorem W_integral (u a : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ t : ℝ, W u v (point a t)) = ((2*π * gaussian v u : ℝ) : ℂ) := by
  let b : ℂ := -(v:ℂ)/2
  let c : ℂ := ((u:ℂ)+v*a)*I
  let d : ℂ := (u:ℂ)*a+v/2*(a:ℂ)^2
  have hb : b.re < 0 := by simp [b]; linarith
  have he (t : ℝ) : W u v (point a t) =
      Complex.exp (b*(t:ℂ)^2+c*t+d) := by
    unfold W point b c d
    congr 1
    linear_combination (v*(t:ℂ)^2/2)*Complex.I_sq
  have h0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hd : d-c^2/(4*b) = ((-u^2/(2*v) : ℝ) : ℂ) := by
    unfold d c b
    rw [mul_pow,Complex.I_sq]
    push_cast
    field_simp
    ring
  have hroot : ((π:ℂ) / -b) ^ (1/2:ℂ) = (↑(√(2*π/v)) : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    unfold b
    push_cast
    congr 1
    field_simp
  have hnorm : √(2*π/v) = 2*π/√(2*π*v) := by
    apply (eq_div_iff (by positivity : √(2*π*v) ≠ 0)).mpr
    rw [← Real.sqrt_mul (by positivity), show 2*π/v*(2*π*v)=(2*π)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  simp_rw [he]
  rw [integral_cexp_quadratic hb,hd,hroot,hnorm,← Complex.ofReal_exp]
  unfold gaussian
  push_cast
  ring

def vert (f : ℂ → ℂ) (u v a : ℝ) : ℂ :=
  ∫ t : ℝ, W u v (point a t) * f (point a t)

theorem gaussian_norm {v : ℝ} (hv : 0 < v) :
    Integrable (gaussian v) ∧ (∫ y : ℝ, gaussian v y) = 1 := by
  have h : gaussian v = fun y : ℝ => exp (-(1/(2*v))*y^2) / √(2*π*v) := by
    funext y
    rw [gaussian,show -y^2/(2*v) = -(1/(2*v))*y^2 by ring]
  rw [h]
  refine ⟨(integrable_exp_neg_mul_sq (by positivity)).div_const _,?_⟩
  rw [integral_div,integral_gaussian,show π/(1/(2*v)) = 2*π*v by field_simp,
    div_self (by positivity)]

theorem pole_integral (u : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Integrable (fun t => W u v (point a t) * (point a t)⁻¹) ∧
      (vert (fun z => z⁻¹) u v a).re ≤ 2*π := by
  let f (t y : ℝ) := W u v (point a t) * Complex.exp (-point a t * y)
  have h1 (t : ℝ) : (∫ y in Set.Ioi (0:ℝ), f t y) =
      W u v (point a t) * (point a t)⁻¹ := by
    unfold f
    rw [integral_const_mul,integral_exp_mul_complex_Ioi (by simp [point,ha])]
    simp
  have h2 (y : ℝ) : (∫ t : ℝ, f t y) = ((2*π * gaussian v (u-y) : ℝ) : ℂ) := by
    simp_rw [f,W_shift]
    exact W_integral (u-y) a hv
  have hf : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have hg := (W_integrable u a hv).norm.mul_prod
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
    apply hg.mono' (by unfold Function.uncurry f W point; fun_prop)
    apply Filter.Eventually.of_forall
    rintro ⟨t,y⟩
    simp [Function.uncurry, f, Complex.norm_exp, point]
  have hp := hf.integral_prod_left
  simp only [Function.uncurry, h1] at hp
  refine ⟨hp,?_⟩
  have hs := integral_integral_swap (f:=f) hf
  have he (y : ℝ) : ((2*π * gaussian v (u-y) : ℝ) : ℂ) =
      ((2*π : ℝ) : ℂ) * (gaussian v (u-y) : ℂ) := by rw [ofReal_mul]
  simp only [h1,h2,he,integral_const_mul,integral_complex_ofReal] at hs
  rw [vert,hs,← ofReal_mul,ofReal_re]
  have hgg := gaussian_norm hv
  have h3 : (∫ y in Set.Ioi (0:ℝ), gaussian v (u-y)) ≤ 1 := by
    have h4 := setIntegral_le_integral (s:=Set.Ioi (0:ℝ)) (hgg.1.comp_sub_left u)
      (Filter.Eventually.of_forall (fun _ => by unfold gaussian; positivity))
    rwa [integral_sub_left_eq_self _ volume u,hgg.2] at h4
  exact mul_le_of_le_one_right (by positivity) h3

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.W_integral
#print axioms FieldTarget.LiuAverage.pole_integral
