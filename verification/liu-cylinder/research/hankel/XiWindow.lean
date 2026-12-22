import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import SquarePrimeBump
import LiuNewtonPrimes

noncomputable section
namespace XiTail
open Real MeasureTheory Set Filter

def W (m : ℕ) (r u : ℝ) := (u^m*exp (-(r*u)))/(m.factorial:ℝ)
def moment (g : ℝ → ℝ) (a : ℝ) (m : ℕ) :=
  ∫ u in Ioi (0:ℝ), g u * W m a u

theorem value (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioi (0:ℝ), W m r u) = (1/r)^(m+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(m:ℝ)+1) (by positivity) hr
  rw [Gamma_nat_eq_factorial, ← Nat.cast_add_one, rpow_natCast] at h
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,rpow_natCast] at h
  unfold W
  rw [integral_div, h, mul_div_cancel_right₀ _ (by positivity)]

theorem intW (m : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (W m r) (Ioi 0) := by
  by_contra h
  have he := value m hr
  rw [integral_undef h] at he
  exact (by positivity : 0 < (1/r)^(m+1)).ne he

theorem tilt (m : ℕ) {r R t : ℝ} (hr : 1 ≤ r) (hR : 0 < R)
    (h : exp t * R ≤ r) :
    exp (m*t) * (1/r)^(m+1) ≤ 1/R^m := by
  have hr' : 0 < r := by linarith
  have he : exp t/r ≤ 1/R := by
    rw [div_le_div_iff₀ hr' hR,one_mul]; exact h
  rw [exp_natCast_mul,pow_succ,← mul_assoc,← mul_pow,mul_one_div (exp t),show 1/R^m=(1/R)^m by rw [div_pow,one_pow]]
  exact (mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le (by norm_num) hr |>.trans (by norm_num))).trans
    (pow_le_pow_left₀ (by positivity) he _)

theorem cheap {a θ : ℝ} (ha : 1000 ≤ a) (ht : 1/2 < θ) (ht' : θ < 1) (m : ℕ) :
    exp (m*(1/12)) * (1/(a-2+a/10))^(m+1) ≤ 1/(a-θ)^m ∧
    exp (m*(-3/26)) * (1/(a-2-a/10))^(m+1) ≤ 1/(a-θ)^m := by
  have h : 0 < a-θ := by linarith
  constructor
  · apply tilt _ (by linarith) h
    have e := Real.exp_bound_div_one_sub_of_interval (x:=1/12) (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right e h.le]
  · apply tilt _ (by linarith) h
    rw [show (-3:ℝ)/26 = -(3/26) by ring, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3/26))
      (show 0 ≤ a-2-a/10 by linarith)]

theorem bump {g C u a r t : ℝ} (m : ℕ) (hu : 0 ≤ u) (_hc : 0 ≤ C)
    (hg : g ≤ C * exp (a*u+t-r*u)) :
    g * W m a u ≤ C * exp t * W m r u := by
  apply (mul_le_mul_of_nonneg_right hg (by unfold W; positivity : 0 ≤ W m a u)).trans
  apply le_of_eq
  rw [show a*u+t-r*u = a*u + (t + -(r*u)) by ring,exp_add,exp_add]
  unfold W
  rw [exp_neg (a*u)]
  field_simp

theorem envelope {g : ℝ → ℝ} {A C a θ U u : ℝ} (m : ℕ)
    (ha : 1000 ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h₁ : 6/5*a*U ≤ m) (h₂ : (m:ℝ) ≤ 13/10*a*U)
    (hc : ∀ u : ℝ, 0 < u → g u ≤ C * exp (2*u))
    (hw : ∀ u ∈ Icc U (3*U/2), g u ≤ A * exp (θ*u)) (hu : 0 < u) :
    g u * W m a u ≤ A * W m (a-θ) u +
      C*exp (m*(1/12))*W m (a-2+a/10) u + C*exp (m*(-3/26))*W m (a-2-a/10) u := by
  have hpos (t : ℝ) : 0 ≤ W m t u := by unfold W; positivity
  have p := mul_nonneg hA (hpos (a-θ))
  have q := mul_nonneg (mul_nonneg hC (exp_pos (m*(1/12))).le) (hpos (a-2+a/10))
  have r := mul_nonneg (mul_nonneg hC (exp_pos (m*(-3/26))).le) (hpos (a-2-a/10))
  have hp : 0 < a := by linarith
  rcases lt_or_ge u U with hl|hl
  · apply le_trans _ (le_add_of_le_of_nonneg (le_add_of_nonneg_left p) r)
    apply bump _ hu.le hC
    apply (hc _ hu).trans
    gcongr
    nlinarith [mul_lt_mul_of_pos_left hl hp]
  rcases lt_or_ge (3*U/2) u with hr|hr
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg p q))
    apply bump _ hu.le hC
    apply (hc _ hu).trans
    gcongr
    nlinarith [mul_lt_mul_of_pos_left hr hp]
  · apply le_trans _ (le_add_of_le_of_nonneg (le_add_of_nonneg_right q) r)
    have hv := bump (g:=g u) (a:=a) (t:=0) (r:=a-θ) m hu.le hA
      (by rw [show a*u+0-(a-θ)*u = θ*u by ring]; exact hw _ ⟨hl,hr⟩)
    simpa using hv

theorem bound {g : ℝ → ℝ} {A C a θ U : ℝ} (m : ℕ)
    (ha : 1000 ≤ a) (ht : 1/2 < θ) (ht' : θ < 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h₁ : 6/5*a*U ≤ m) (h₂ : (m:ℝ) ≤ 13/10*a*U)
    (hc : ∀ u : ℝ, 0 < u → g u ≤ C * exp (2*u))
    (hw : ∀ u ∈ Icc U (3*U/2), g u ≤ A * exp (θ*u)) :
    moment g a m ≤ (A+2*C)/(a-θ)^m := by
  have hR : 0 < a-θ := by linarith
  have hL : 0 < a-2+a/10 := by linarith
  have hH : 0 < a-2-a/10 := by linarith
  by_cases hi : IntegrableOn (fun u => g u * W m a u) (Ioi 0)
  · have h0 := (intW m hR).const_mul A
    have h1 := (intW m hL).const_mul (C*exp (m*(1/12)))
    have h2 := (intW m hH).const_mul (C*exp (m*(-3/26)))
    refine (integral_mono_ae hi ((h0.add h1).add h2)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        envelope m ha hA hC h₁ h₂ hc hw (mem_Ioi.mp hu))).trans ?_
    rw [integral_add' (h0.add h1) h2,integral_add' h0 h1]
    simp only [integral_const_mul,value m hR,value m hL,value m hH]
    have hbase := tilt m (show 1 ≤ a-θ by linarith) hR (t:=0) (by simp)
    rw [mul_zero,exp_zero,one_mul] at hbase
    obtain ⟨hl,hh⟩ := cheap ha ht ht' m
    rw [show (A+2*C)/(a-θ)^m = A*(1/(a-θ)^m)+C*(1/(a-θ)^m)+C*(1/(a-θ)^m) by ring]
    simp only [mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbase hA)
      (mul_le_mul_of_nonneg_left hl hC)) (mul_le_mul_of_nonneg_left hh hC)
  · unfold moment
    rw [integral_undef hi]
    positivity

def Windows (g : ℝ → ℝ) (θ : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ B : ℝ, ∃ U : ℝ, B ≤ U ∧ ∀ u ∈ Icc U (3*U/2), g u ≤ A*exp (θ*u)

theorem orders {g : ℝ → ℝ} {C a θ : ℝ}
    (ha : 1000 ≤ a) (ht : 1/2 < θ) (ht' : θ < 1) (hC : 0 ≤ C)
    (hc : ∀ u : ℝ, 0 < u → g u ≤ C * exp (2*u))
    (hw : Windows g θ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ j : ℕ, ∃ A : ℝ,
      ∀ᶠ n in atTop, moment g a (k n+j) ≤ A / (a-θ)^(k n+j) := by
  obtain ⟨A,hA,hU⟩ := hw
  choose U hlow hwin using fun n : ℕ => hU (n:ℝ)
  let k : ℕ → ℕ := fun n => ⌈5/4*a*U n⌉₊
  have aux (n : ℕ) : (1000:ℝ)*n ≤ a*U n := by
    have := hlow n
    gcongr
  have hk (n : ℕ) : 5/4*a*U n ≤ k n := Nat.le_ceil _
  have hu (n : ℕ) : 0 ≤ U n := le_trans (Nat.cast_nonneg _) (hlow n)
  refine ⟨k,tendsto_atTop_mono (fun n => show n ≤ k n by
    exact_mod_cast (show (n:ℝ) ≤ k n by linarith [hk n,aux n,Nat.cast_nonneg (α:=ℝ) n]))
      tendsto_id,fun j => ⟨A+2*C,?_⟩⟩
  filter_upwards [eventually_ge_atTop (j+1)] with n hn
  have he : (j:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hkn : (k n:ℝ) < 5/4*a*U n + 1 := Nat.ceil_lt_add_one
    (mul_nonneg (by linarith) (hu n))
  apply bound _ ha ht ht' hA hC _ _ hc (hwin n)
  · push_cast; linarith [hk n,aux n,Nat.cast_nonneg (α:=ℝ) j]
  · push_cast; linarith [aux n]
#print axioms value
#print axioms bound
#print axioms orders
end XiTail
end

noncomputable section
namespace XiTail
open MeasureTheory Set Filter
set_option maxHeartbeats 900000

theorem positiveSeries (g : ℝ → ℝ) (hm : Measurable g) (hg : ∀ u, 0 ≤ g u)
    {C : ℝ} (hC : ∀ u, g u ≤ C*Real.exp (2*u))
    {a : ℝ} (ha : 1000 ≤ a) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (moment g a n:ℂ)*z^n)
      (∫ u : ℝ in Ioi 0, (g u : ℂ)* Complex.exp (-(((a:ℂ)-z)*u))) := by
  let t := fun (n : ℕ) (u : ℝ) => g u * W n a u * ‖z‖^n
  have tsum (u : ℝ) : HasSum (fun n => t n u) (g u*Real.exp (-((a-‖z‖)*u))) := by
    have e := (NormedSpace.expSeries_div_hasSum_exp (u*‖z‖)).mul_left
      (g u * Real.exp (-(a*u)))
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
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e,abs_of_nonneg (hg u),t,le_refl]
  · exact Eventually.of_forall (fun u => (tsum u).summable)
  · simp_rw [fun u => (tsum u).tsum_eq]
    have hv := (integrableOn_exp_mul_Ioi (a:=2-(a-‖z‖)) (by linarith) 0).const_mul C
    refine hv.mono' (by fun_prop) ?_
    refine Eventually.of_forall fun u => ?_
    simp only [Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_of_nonneg (hg u)]
    have e := mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos (-((a-‖z‖)*u))).le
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

#print axioms positiveSeries
end XiTail
end
noncomputable section
namespace XiTail
open MeasureTheory Filter Set Real
set_option maxHeartbeats 900000
def adjust (g : ℝ → ℝ) (c u : ℝ) := g u - u*exp u + c*exp u

theorem adjustBound {g : ℝ → ℝ} {C : ℝ} (c : ℝ) (hc : ∀ u, g u ≤ C*exp (2*u))
    (u : ℝ) (hu : 0 < u) : adjust g c u ≤ (C+|c|)*exp (2*u) := by
  unfold adjust
  rw [add_mul]
  exact add_le_add ((sub_le_self _ (by positivity)).trans (hc u))
    (mul_le_mul (le_abs_self c) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (abs_nonneg _))

theorem adjustMoment (g : ℝ → ℝ) (hm : Measurable g) (hg : ∀ u, 0 ≤ g u)
    {C : ℝ} (hC : ∀ u, g u ≤ C*exp (2*u))
    {a : ℝ} (ha : 1000 ≤ a) (c : ℝ) (n : ℕ) :
    moment (adjust g c) a n = moment g a n - (n+1:ℝ)/(a-1)^(n+2) + c/(a-1)^(n+1) := by
  have ha' : 0 < a-1 := by linarith
  have hi : IntegrableOn (fun u => g u * W n a u) (Ioi 0) := by
    refine ((intW n (by linarith : 0 < a-2)).const_mul C).mono' (by unfold W; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp : 0 < u := hu
    have he : 0 ≤ W n a u := by unfold W; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hg u) he)]
    refine (mul_le_mul_of_nonneg_right (hC u) he).trans (le_of_eq ?_)
    unfold W
    rw [show -((a-2)*u) = 2*u + -(a*u) by ring,exp_add]
    ring
  have hid (u : ℝ) : adjust g c u * W n a u =
      g u * W n a u - ((n:ℝ)+1)*W (n+1) (a-1) u + c*W n (a-1) u := by
    simp only [adjust,W,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show -((a-1)*u) = u + -(a*u) by ring,exp_add,pow_succ]
    field_simp
  have hi' := (intW (n+1) ha').const_mul ((n:ℝ)+1)
  unfold moment
  simp_rw [hid]
  have hs : IntegrableOn (fun u => g u * W n a u - ((n:ℝ)+1) * W (n+1) (a-1) u) (Ioi 0) := hi.sub hi'
  rw [integral_add hs ((intW n ha').const_mul c), integral_sub hi hi',
    integral_const_mul, integral_const_mul,value _ ha',value _ ha',div_pow,div_pow,one_pow,one_pow]
  ring

open scoped Topology
theorem geomTwo {R : ℝ} (hR : 0 < R) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => (((n+1:ℝ)/R^(n+2):ℝ):ℂ) * z^n)
      (1/((R:ℂ)-z)^2) := by
  have h0 : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hR] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have h1 : ‖z/(R:ℂ)‖ < 1 := by
    rw [norm_div,Complex.norm_of_nonneg hR.le,div_lt_one hR]
    exact hz
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 1 h1).mul_left (1/(R:ℂ)^2)
  rw [show 1/(R:ℂ)^2 * (1/(1-z/(R:ℂ))^(1+1)) = 1/((R:ℂ)-z)^2 by
    rw [show 1-z/(R:ℂ) = (R-z)/R by field_simp, div_pow]; norm_num; field_simp] at hs
  refine hs.congr_fun fun n => ?_
  rw [Nat.choose_one_right,div_pow]
  push_cast
  rw [pow_add]
  ring
#print axioms geomTwo
#print axioms adjustMoment
end XiTail
end
/- Adapted from RESULTS/erh-newton-review-437/LiuNewtonShell.lean.
   The extra parameter b records the term at zero after removing a zero x. -/
noncomputable section
namespace FieldTarget.NewtonReview.Xi
open Metric Filter Topology Complex Set Newton
variable {F : ℂ → ℂ} {a d : ℝ}

def H (F : ℂ → ℂ) (b s : ℂ) :=
  (1 + logDeriv F 1 + b - dslope (logDeriv F) 1 s)/s
def Series (F : ℂ → ℂ) (b : ℂ) (a : ℝ) (q : ℕ → ℂ) : Prop :=
  ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => q n*z^n) (H F b (a-z))

theorem formula (s : ℂ) (hs : s ≠ 1) :
    H F 0 s = (s*(1+logDeriv F 1)-(1+logDeriv F s))/(s*(s-1)) := by
  rw [H,dslope_of_ne _ hs,slope_def_field]
  by_cases h : s = 0
  · simp [h]
  field_simp
  ring

theorem remove (x : ℂ) (k : ℕ) (G : ℂ → ℂ)
    (he : F = fun z => (z-x)^k * G z)
    (hG : Differentiable ℂ G) (hx : (a:ℂ)-x ≠ 0) (hG₀ : G a ≠ 0)
    (hg1 : G 1 ≠ 0) (ha : 1 < a) (hx0 : x ≠ 0) (hx1 : 1-x ≠ 0)
    (b : ℂ) (q : ℕ → ℂ) (hs : Series F b a q) :
    Series G (b-k/x) a
      (fun n => q n - (k/(x*(1-x)))/((a:ℂ)-x)^(n+1)) := by
  have hl (s : ℂ) (hn : s-x ≠ 0) (hg : G s ≠ 0) :
      logDeriv F s = k/(s-x)+logDeriv G s := by
    rw [he,logDeriv_fun_mul (f:=fun w : ℂ => (w-x)^k) (g:=G) s (pow_ne_zero k hn) hg
      (by fun_prop) (hG _)]
    have hd := (hasDerivAt_id' s).sub_const x
    rw [show (fun w : ℂ => (w-x)^k) = (fun w => (w-x)^(k:ℤ)) by simp,
      logDeriv_fun_zpow hd.differentiableAt,logDeriv_apply,hd.deriv]
    simp only [Int.cast_natCast]; ring
  have h1 (s : ℂ) (hn : s-x ≠ 0) (hg : G s ≠ 0) (h0 : s ≠ 0) (hh : s ≠ 1) :
      H F b s - (k/(s-x))*(x*(1-x))⁻¹ = H G (b-k/x) s := by
    unfold H
    rw [dslope_of_ne _ hh, dslope_of_ne _ hh, slope_def_field,slope_def_field,
      hl s hn hg,hl 1 hx1 hg1]
    field_simp
    ring
  have hg : ContinuousAt (fun z : ℂ => G (a-z)) 0 := hG.continuous.continuousAt.comp
    (by fun_prop : ContinuousAt (fun z : ℂ => (a:ℂ)-z) 0)
  have ht : ContinuousAt (fun z : ℂ => (a:ℂ)-z) 0 := by fun_prop
  have hn0 : (a:ℂ)-0 ≠ 0 := by simp; linarith
  have hn1 : (a:ℂ)-0 ≠ 1 := by simp; linarith
  filter_upwards [hs,shifted_geom hx k,hg.eventually_ne (by simpa using hG₀ : G (a-0) ≠ 0),
    ht.eventually_ne hn0, ht.eventually_ne hn1,
    ht.eventually_ne (by simpa using sub_ne_zero.mp hx : (a:ℂ)-0 ≠ x)]
      with z hz hz' hg' h0 hne hnx
  have hp := hz.sub (hz'.mul_right (x*(1-x))⁻¹)
  rw [show (a:ℂ)-x-z=a-z-x by ring, h1 _ (sub_ne_zero.mpr hnx) hg' h0 hne] at hp
  exact hp.congr_fun (fun n => by ring)

theorem empty (q : ℕ → ℂ) (b : ℂ) (hF : Differentiable ℂ F)
    (hd : 0 < d) (ha : d < a) (hne : ∀ z ∈ closedBall (a:ℂ) d, F z ≠ 0)
    (hs : Series F b a q) :
    Tendsto (fun n => (d:ℂ)^(n+1) * q n) atTop (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := expand_closed hF.continuous hd hne
  let L : ℂ → ℂ := fun z => H F b (a-z)
  have hdif : DifferentiableOn ℂ L (ball 0 (min r a)) := by
    intro z hz
    have hzn : ‖z‖ < min r a := by simpa only [mem_ball,dist_zero_right] using hz
    have h0 : (a:ℂ)-z ≠ 0 := by
      intro he
      have hh := (lt_min_iff.mp hzn).2
      rw [← sub_eq_zero.mp he, Complex.norm_of_nonneg (by linarith : 0 ≤ a)] at hh
      exact lt_irrefl _ hh
    have hin : (a:ℂ)-z ∈ ball (a:ℂ) r := by
      simpa only [mem_ball,dist_eq_norm,show (a:ℂ)-z-a = -z by ring,norm_neg] using
        (lt_min_iff.mp hzn).1
    have hl : AnalyticAt ℂ (logDeriv F) (a-z) :=
      (hF.deriv.analyticAt _).div (hF.analyticAt _) (h _ hin)
    have ht := (hasDerivAt_id' z).const_sub (a:ℂ)
    exact ((differentiableAt_const _).sub (((hl.dslope 1).differentiableAt).comp z
      ht.differentiableAt) |>.div ht.differentiableAt h0).differentiableWithinAt
  have hz : (d:ℂ) ∈ ball (0:ℂ) (min r a) := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hd.le]; exact lt_min hr ha
  have hq := (from_series (L:=L) (c:=q) hs).2
  have ht := (sum_on_ball hdif hz).summable.tendsto_atTop_zero.const_mul (d:ℂ)
  rw [mul_zero] at ht
  exact ht.congr' (.of_forall fun n => by rw [hq]; ring)
theorem packet (s : Finset ℂ) {q : ℕ → ℂ} (hF : Differentiable ℂ F)
    (h0 : F a ≠ 0) (hd : 0 < d) (ha : 1 < a) (hda : d < a) (h1 : F 1 ≠ 0) (b : ℂ)
    (hzero : ∀ z, z ∈ s ↔ z ∈ closedBall (a:ℂ) d ∧ F z = 0)
    (hs : Series F b a q) :
    ∃ w : ℂ → ℕ, (∀ x ∈ s, 0 < w x) ∧ Tendsto (fun n : ℕ =>
      (d:ℂ)^(n+1) * q n - ∑ x ∈ s, ((w x:ℂ)/(x*(1-x))) * ((d:ℂ)/(a-x))^(n+1)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing F q b with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    simp only [Finset.sum_empty, sub_zero]
    exact Xi.empty q b hF hd hda (fun z hz he => Finset.notMem_empty z ((hzero z).mpr ⟨hz,he⟩)) hs
  | @insert x s hx ih =>
    have hx0 := ((hzero x).mp (Finset.mem_insert_self _ _)).2
    obtain ⟨k,G,hk,hG,hgx,he⟩ := remove_zero hF h0 hx0
    have hax : (a:ℂ)-x ≠ 0 := sub_ne_zero.mpr (fun h => h0 (h ▸ hx0))
    have hg0 : G a ≠ 0 := by
      intro h
      apply h0
      simp [he,h]
    have hgzero (z : ℂ) : z ∈ s ↔ z ∈ closedBall (a:ℂ) d ∧ G z = 0 := by
      by_cases h : z = x
      · simp [h,hx,hgx]
      have hh := hzero z
      rw [Finset.mem_insert,or_iff_right h,he,mul_eq_zero,
        or_iff_right (pow_ne_zero _ (sub_ne_zero.mpr h))] at hh
      exact hh
    have hx1 : 1-x ≠ 0 := sub_ne_zero.mpr (fun h => h1 (h ▸ hx0))
    have hg1 : G 1 ≠ 0 := by
      intro hh
      apply h1
      simp [he,hh]
    have hxne : x ≠ 0 := by
      have hin := ((hzero x).mp (Finset.mem_insert_self _ _)).1
      intro h
      rw [h,mem_closedBall,dist_zero_left,Complex.norm_of_nonneg (by linarith : 0 ≤ a)] at hin
      exact (not_le.mpr hda) hin
    obtain ⟨w,hw,ht⟩ := ih hG hg0 hg1 (b-k/x) hgzero
      (remove x k G he hG hax hg0 hg1 ha hxne hx1 b q hs)
    refine ⟨Function.update w x k,?_,?_⟩
    · intro y hy
      by_cases h : y = x
      · simpa [h] using hk
      simpa [h] using hw y ((Finset.mem_insert.mp hy).resolve_left h)
    apply ht.congr' (.of_forall fun n => ?_)
    rw [Finset.sum_insert hx,Function.update_self]
    have hh : (∑ y ∈ s, (((Function.update w x k y):ℂ)/(y*(1-y)))*((d:ℂ)/(a-y))^(n+1)) =
        ∑ y ∈ s, ((w y:ℂ)/(y*(1-y)))*((d:ℂ)/(a-y))^(n+1) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Function.update_of_ne (show y ≠ x from fun h => hx (h ▸ hy))]
    rw [hh,div_pow]
    ring


#print axioms formula
#print axioms packet
end FieldTarget.NewtonReview.Xi
end

namespace XiWindow

theorem power (v : ℂ) (hv : ‖v‖ = 1) (hne : v ≠ 1) :
    ∃ m : ℕ, (v^m).re ≤ 0 := by
  by_contra! h
  have hsq (k : ℕ) := Complex.sq_norm_sub_sq_re (v^k)
  simp only [norm_pow, hv, one_pow] at hsq
  have hd : 0 < 1 - v.re := by
    have hr := Complex.re_le_norm v
    rw [hv] at hr
    by_contra! he
    have heq : v.re = 1 := by linarith
    have hi := hsq 1
    rw [pow_one, heq] at hi
    apply hne
    apply Complex.ext
    · simpa using heq
    · rw [Complex.one_im]
      nlinarith
  have growth (n : ℕ) : ((n:ℝ)+1)*(1-v.re) ≤ 1-(v^(2^n)).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := h (2^n)
      have hs := hsq (2^n)
      rw [pow_succ 2 n, pow_mul, sq (v ^ (2^n)), Complex.mul_re, Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le, mul_nonneg hk.le (show 0 ≤ 1-(v^(2^n)).re by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le])]
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(1-v.re))
  have hmul := (div_lt_iff₀ hd).mp hn
  nlinarith [growth n, h (2^n)]

#print axioms power
end XiWindow


open Filter Finset
namespace XiLong

theorem separate {ι : Type} (s : Finset ι) (v c : ι → ℂ)
    (hv : Function.Injective v) (hu : ∀ i, ‖v i‖ = 1) (k : ℕ → ℕ)
    (h : ∀ j < s.card, Tendsto (fun n => ∑ i ∈ s, c i * v i ^ (k n + j)) atTop (nhds 0))
    (i : ι) (hi : i ∈ s) : c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c i with
  | empty => simp at hi
  | @insert a s ha ih =>
    have hz : ∀ b ∈ s, c b = 0 := by
      intro b hb
      have t : c b * (v b - v a) = 0 := by
        refine ih (fun l => c l * (v l - v a)) ?_ b hb
        intro j hj
        rw [Finset.card_insert_of_notMem ha] at h
        have u := (h (j+1) (by omega)).sub ((h j (by omega)).mul_const (v a))
        simp only [zero_mul, sub_zero] at u
        refine u.congr' (Eventually.of_forall fun n => ?_)
        simp only [sum_insert ha, ← Nat.add_assoc, pow_succ, add_mul, sum_mul]
        rw [add_sub_add_comm, ← sum_sub_distrib]
        have he : c a * (v a ^ (k n + j) * v a) - c a * v a ^ (k n + j) * v a = 0 := by ring
        rw [he, zero_add]
        apply sum_congr rfl
        intros
        ring
      exact (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr (hv.ne (by rintro rfl; contradiction)))
    rcases mem_insert.mp hi with rfl | hi
    · have u := (h 0 (by simp [ha])).norm
      have t : Tendsto (fun _ : ℕ => ‖c i‖) atTop (nhds 0) := by
        rw [norm_zero] at u
        refine u.congr' (Eventually.of_forall fun n => ?_)
        rw [sum_insert ha, sum_eq_zero (fun b hb => by rw [hz b hb, zero_mul]), add_zero,
          norm_mul, norm_pow, hu, one_pow, mul_one]
      exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t)
    · exact hz _ hi
#print axioms separate
end XiLong


namespace XiSingleSide
open Filter Finset
noncomputable section
variable {ι : Type}

def upper (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ ε

def seqR (s : Finset ι) (v c : ι → ℂ) (r : ℕ) : ℝ :=
  (∑ i ∈ s, c i * v i ^ r).re

def fac (t : ℝ) (m : ℕ) (z : ℂ) : ℂ := 1+(t:ℂ)*z^m+z^(2*m)

theorem existsKill (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ m, fac t m z = 0 := by
  obtain ⟨m, hm⟩ := XiWindow.power z hz hne
  refine ⟨-2*(z^m).re, by linarith, m, ?_⟩
  have h := Complex.sq_norm_sub_sq_re (z^m)
  rw [norm_pow, hz, one_pow] at h
  unfold fac
  rw [two_mul, pow_add]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] <;> nlinarith

theorem shift (s : Finset ι) (v c : ι → ℂ) (t : ℝ) (m r : ℕ) :
    seqR s v (fun i => c i * fac t m (v i)) r =
    seqR s v c r + t * seqR s v c (r+m) + seqR s v c (r+2*m) := by
  unfold seqR
  rw [← Complex.re_ofReal_mul, ← Complex.add_re, ← Complex.add_re]
  congr 1
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [fac,pow_add]; ring

theorem lower (s : Finset ι) (v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (k : ℕ → ℕ) (active : Finset ι) (c : ι → ℂ)
    (hc : ∀ i ∈ s, v i = 1 → 0 ≤ (c i).re)
    (hs : ∀ i ∈ s, v i ≠ 1 → i ∉ active → c i = 0)
    (hu : ∀ j, upper fun n => seqR s v c (k n+j)) :
    ∀ j, upper fun n => -seqR s v c (k n+j) := by
  classical
  induction active using Finset.induction_on generalizing c with
  | empty =>
    intro j ε he
    apply Eventually.of_forall
    intro n
    suffices 0 ≤ seqR s v c (k n+j) by linarith
    rw [seqR, Complex.re_sum]
    refine sum_nonneg fun i hi => ?_
    by_cases h : v i = 1
    · simpa [h] using hc i hi h
    · simp [hs i hi h (notMem_empty _)]
  | @insert a rest ha ih =>
    by_cases h : v a = 1
    · apply ih c hc _ hu
      intro i hi hv' hn
      exact hs i hi hv' (by simp [hn]; rintro rfl; contradiction)
    obtain ⟨t,ht,m,hm⟩ := existsKill (v a) (hv a) h
    let b := fun i => c i * fac t m (v i)
    have hb : ∀ i ∈ s, v i = 1 → 0 ≤ (b i).re := by
      intro i hi he
      have hp := hc i hi he
      simp [b, fac, he, Complex.mul_re]
      nlinarith
    have hs' : ∀ i ∈ s, v i ≠ 1 → i ∉ rest → b i = 0 := by
      intro i hi hne hn
      by_cases e : i = a
      · simp [b,e,hm]
      · simp [b,hs i hi hne (by simp [e,hn])]
    have hshift (j n : ℕ) : seqR s v b (k n+j) =
        seqR s v c (k n+j) + t * seqR s v c (k n+(j+m)) + seqR s v c (k n+(j+2*m)) := by
      simp only [b, shift, Nat.add_assoc]
    have sm (ε : ℝ) (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ+t*δ+δ=ε := by
      have hh : 0 < t+2 := by linarith
      refine ⟨ε/(t+2),div_pos he hh,?_⟩
      field_simp
      ring
    have hub : ∀ j, upper fun n => seqR s v b (k n+j) := by
      intro j ε he
      obtain ⟨δ,hδ,eq⟩ := sm ε he
      filter_upwards [hu j δ hδ, hu (j+m) δ hδ, hu (j+2*m) δ hδ] with n h1 h2 h3
      rw [hshift]
      linarith only [h1, mul_le_mul_of_nonneg_left h2 ht, h3,eq]
    intro j ε he
    obtain ⟨δ,hδ,eq⟩ := sm ε he
    filter_upwards [ih b hb hs' hub j δ hδ, hu (j+m) δ hδ, hu (j+2*m) δ hδ] with n h1 h2 h3
    rw [hshift] at h1
    linarith only [h1, mul_le_mul_of_nonneg_left h2 ht, h3,eq]

theorem oneSided (s : Finset ι) (v c : ι → ℂ)
    (hv : Function.Injective v) (hu : ∀ i, ‖v i‖ = 1) (k : ℕ → ℕ)
    (hc : ∀ i ∈ s, v i = 1 → 0 ≤ (c i).re)
    (hr : ∀ r : ℕ, (∑ i ∈ s, c i * v i ^ r).im = 0)
    (h : ∀ j, upper fun n => seqR s v c (k n+j)) (i : ι) (hi : i ∈ s) :
    c i = 0 := by
  have hl := lower s v hu k s c hc (fun _ hx _ hn => (hn hx).elim) h
  apply XiLong.separate s v c hv hu k _ i hi
  intro j _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' := half_pos he
  filter_upwards [h j _ he', hl j _ he'] with n h1 h2
  rw [dist_eq_norm, sub_zero]
  have hreal : ∑ i ∈ s, c i * v i ^ (k n+j) = (seqR s v c (k n+j) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hr _
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith
#print axioms existsKill
#print axioms shift
#print axioms lower
#print axioms oneSided
end
end XiSingleSide
namespace FieldTarget.NewtonReview.Xi
open Metric Filter Topology Complex Newton XiSingleSide
open SquareTest SquareTest.SpectralReview NumberField ArtinPrimitiveRootsConjecture

-- A bound along one sequence of orders, with a constant for each fixed offset.
def Readings (q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ j : ℕ, ∃ A : ℝ,
    ∀ᶠ n in atTop, q (k n+j) ≤ A / R^(k n+j)

theorem scale {q : ℕ → ℝ} {d R : ℝ} (hd : 0 < d) (hr : d < R)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (A : ℝ) (hA : ∀ᶠ n in atTop, q (k n) ≤ A/R^(k n)) :
    upper (fun n => d^(k n+1)*q (k n)) := by
  have hp : 0 < R := lt_trans hd hr
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hd hp).le
    ((div_lt_one hp).mpr hr)).comp hk).const_mul (d*A)
  rw [mul_zero] at ht
  intro ε hε
  filter_upwards [hA,ht.eventually (gt_mem_nhds hε)] with n hn he
  refine (mul_le_mul_of_nonneg_left hn (pow_pos hd _).le).trans ?_
  change d*A*(d/R)^(k n) < ε at he
  rw [div_pow] at he
  rw [pow_succ]
  convert he.le using 1
  ring

theorem noPacket {ι : Type} [Fintype ι] [Nonempty ι] (v c : ι → ℂ)
    (hv : Function.Injective v) (hu : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i, v i = 1 → 0 ≤ (c i).re) (hne : ∀ i, c i ≠ 0)
    (q : ℕ → ℝ) (k : ℕ → ℕ)
    (hs : ∀ j : ℕ, upper (fun n => q (k n+j)))
    (err : ∀ j : ℕ, Tendsto (fun n => (q (k n+j):ℂ) -
      ∑ i, c i*v i^(k n+j+1)) atTop (𝓝 0)) : False := by
  let l := fun n => k n+1
  have ht (j : ℕ) : Tendsto (fun n => q (k n+j) - seqR Finset.univ v c (l n+j))
      atTop (𝓝 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (err j)
    simpa only [Function.comp_def, Complex.sub_re,Complex.ofReal_re,Complex.zero_re,
      seqR,l, Nat.add_right_comm (k _) 1 j] using h
  have hupper (j : ℕ) : upper (fun n => seqR Finset.univ v c (l n+j)) := by
    intro ε he
    filter_upwards [hs j _ (half_pos he), (ht j).eventually
      (lt_mem_nhds (neg_neg_of_pos (half_pos he)))] with n h1 h2
    linarith
  have hl := lower Finset.univ v hu l Finset.univ c (fun i _ => hc i)
    (fun i hi _ hh => (hh hi).elim) hupper
  have hq (j : ℕ) : Tendsto (fun n => q (k n+j)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => seqR Finset.univ v c (l n+j)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hupper j _ (half_pos hε), hl j _ (half_pos hε)] with n h1 h2
      rw [Real.dist_eq,sub_zero,abs_lt]
      constructor <;> linarith
    simpa only [sub_add_cancel,add_zero] using (ht j).add h0
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  apply hne i
  refine XiLong.separate Finset.univ v c hv hu l ?_ i (Finset.mem_univ _)
  intro j _
  have hq' := Complex.continuous_ofReal.continuousAt.tendsto.comp (hq j)
  have ht' := hq'.sub (err j)
  simpa only [Function.comp_def,sub_sub_cancel,Complex.ofReal_zero,sub_zero,l,
    Nat.add_right_comm (k _) 1 j] using ht'

theorem disk {F : ℂ → ℂ} {a R : ℝ} (ha : 1 < a) (hr : R < a)
    (hF : Differentiable ℂ F) (hright : ∀ z : ℂ, 1 ≤ z.re → F z ≠ 0)
    (q : ℕ → ℝ) (hs : Series F 0 a (fun n => (q n:ℂ))) (hb : Readings q R) :
    ∀ z ∈ ball (a:ℂ) R, F z ≠ 0 := by
  classical
  intro z hz hz₀
  have h0 := hright (a:ℂ) (by simpa using ha.le)
  obtain ⟨d,hd,hR,s,hne,hzero,hshell⟩ := nearest hF h0 hz hz₀
  obtain ⟨w,hw,ht⟩ := packet s hF h0 hd ha (hR.trans hr)
    (hright 1 (by simp)) 0 hzero hs
  let u := fun i : s => (d:ℂ)/((a:ℂ)-i.val)
  let c := fun i : s => (w i:ℂ)/(i.val*(1-i.val))
  have hu (i : s) : ‖u i‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_of_nonneg hd.le,hshell i i.property,div_self hd.ne']
  have hi : Function.Injective u := by
    intro i j h
    simp only [u,div_eq_mul_inv] at h
    have e := mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne') h
    exact Subtype.ext (sub_right_injective (inv_inj.mp e))
  have bounds (i : s) : 0 < i.val.re ∧ i.val.re < 1 := by
    have h := Complex.re_le_norm ((a:ℂ)-i.val)
    rw [hshell _ i.property,Complex.sub_re,Complex.ofReal_re] at h
    exact ⟨by linarith,lt_of_not_ge (fun he => hright _ he ((hzero _).mp i.property).2)⟩
  have hc (i : s) (_ : u i = 1) : 0 ≤ (c i).re := by
    obtain ⟨hp,hl⟩ := bounds i
    simp only [c,Complex.div_re,Complex.natCast_re,Complex.natCast_im,zero_mul,zero_div,
      add_zero,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
    have hpos : 0 ≤ i.val.re*(1-i.val.re)-i.val.im*(0-i.val.im) := by nlinarith [sq_nonneg i.val.im]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hpos) (Complex.normSq_nonneg _)
  have hn (i : s) : c i ≠ 0 := by
    obtain ⟨hp,hl⟩ := bounds i
    have hix : i.val ≠ 0 := by intro h; simp [h] at hp
    have hi1 : i.val ≠ 1 := by intro h; simp [h] at hl
    exact div_ne_zero (by exact_mod_cast (hw _ i.property).ne')
      (mul_ne_zero hix (sub_ne_zero.mpr hi1.symm))
  obtain ⟨k,hk,hb'⟩ := hb
  have hkj (j : ℕ) : Tendsto (fun n => k n+j) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hk
  have : Nonempty s := hne.to_subtype
  apply noPacket u c hi hu hc hn (fun m => d^(m+1)*q m) k
  · intro j
    obtain ⟨A,hA⟩ := hb' j
    exact scale hd hR _ (hkj j) A hA
  · intro j
    apply (ht.comp (hkj j)).congr' (.of_forall fun n => ?_)
    simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_pow,c,u]
    rw [← Finset.sum_attach s]
    rfl

#print axioms disk

open DedekindZetaZeroFree.AbelianQuotient
variable (K : Type) [Field K] [NumberField K]

def MomentCriterion : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ z : ℂ, 1 < z.re → F z = (z-1)*dedekindZeta K z) ∧
    ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ L : ℝ, ∃ a : ℝ, L < a ∧
      ∃ q : ℕ → ℝ, Series F 0 a (fun n => (q n:ℂ)) ∧ Readings q (a-θ)

theorem field (hm : MomentCriterion K) : DedekindZetaRH K := by
  obtain ⟨F,hF,he,h⟩ := hm
  have outside (z : ℂ) (hl : 1/2 < z.re) : F z ≠ 0 := by
    by_cases hu : 1 ≤ z.re
    · exact PrimeEdge.closed_right K hF he hu
    let θ := (1/2+z.re)/2
    have ht : 1/2 < θ := by dsimp [θ]; linarith
    have ht' : θ < z.re := by dsimp [θ]; linarith
    obtain ⟨a,ha,q,hs,hb⟩ := h θ ht (by linarith)
      (max 1 ((z.re^2+z.im^2)/(2*(z.re-θ))))
    obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp ha
    have ha₃ := (div_lt_iff₀ (by linarith : 0 < 2*(z.re-θ))).mp ha₂
    apply disk ha₁ (by linarith : a-θ < a) hF (fun _ h' => PrimeEdge.closed_right K hF he h') q hs hb z
    rw [mem_ball,Complex.dist_eq_re_im,Complex.ofReal_re,Complex.ofReal_im,
      Real.sqrt_lt (by nlinarith)]
    all_goals nlinarith [sq_nonneg θ]
  apply (PaintBlock.entire_iff_field K).mp
  refine ⟨F,hF,he,?_⟩
  intro s hp hz
  rcases lt_trichotomy s.re (1/2) with hs | hs | hs
  · have hz' : mixedThetaEntireReading K s = 0 := by
      have e := mixedTheta_completion_eq_sub K (PaintBlock.remove_at_one K hF he) s hp (by linarith)
      change s*(1-s)*(dedekindGammaFactor K s * (F s / (s-1))) =
        mixedThetaEntireReading K s at e
      rw [← e]
      simp [hz]
    have hr : mixedThetaEntireReading K (1-s) = 0 := by
      rw [factorD] at hz' ⊢
      dsimp only at hz' ⊢
      rw [show (1-s-1/2)^2=(s-1/2)^2 by ring]
      exact hz'
    have hc := congrFun (completion K hF he) (1-s)
    have hright : 1/2 < (1-s).re := by simp; linarith
    have hn : 1-s ≠ 0 := by intro eq; simp [eq] at hright; norm_num at hright
    exact (mul_ne_zero (neg_ne_zero.mpr hn) (outside (1-s) hright)
       (hc.symm.trans (by simp [hr]))).elim
  · exact hs
  · exact (outside s hs hz).elim

theorem matrices (h : MomentCriterion K) : ∀ n, (freshMatrix K n).PosSemidef :=
  (field_iff_psd K).mp (field K h)

theorem allFields (h : ∀ (L : Type) [Field L] [NumberField L], MomentCriterion L) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  statement_iff_psd.mpr fun L _ _ => matrices L (h L)
#print axioms field
#print axioms matrices
#print axioms allFields

end FieldTarget.NewtonReview.Xi

noncomputable section
namespace XiIdeal
open FieldTarget
open DedekindZetaZeroFree.Odlyzko EulerFactorLogDerivative
open NumberField MeasureTheory Set
variable (K : Type) [Field K] [NumberField K]

theorem mass_series {a : ℝ} (ha : 1 < a) :
    HasSum (Newton.mass K a) (Newton.b K a 0) := by
  simpa using Newton.prime_moment K ha 0

def ramp (p : Newton.Powers K) (u : ℝ) : ℝ :=
  Real.log (primeIdealNorm K p.1) * max (Real.exp (u-Newton.rate K p)-1) 0

def prime (u : ℝ) : ℝ := ∑' p, ramp K p u

theorem ramp_nonneg (p : Newton.Powers K) (u : ℝ) : 0 ≤ ramp K p u :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K p.1).le))
    (le_max_right _ _)

theorem ramp_le (p : Newton.Powers K) (u : ℝ) :
    ramp K p u ≤ Newton.mass K 2 p * Real.exp (2*u) := by
  unfold ramp Newton.mass
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K p.1).le))
  refine max_le ?_ (Real.exp_pos _).le
  by_cases h : Newton.rate K p ≤ u
  · exact (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr (by linarith))
  · have he := Real.exp_le_exp.mpr (show u-Newton.rate K p ≤ 0 by linarith)
    rw [Real.exp_zero] at he
    linarith [Real.exp_pos (-2 * Newton.rate K p + 2 * u)]

theorem ramp_sum (u : ℝ) : Summable (fun p => ramp K p u) :=
  Summable.of_nonneg_of_le (fun p => ramp_nonneg K p u) (fun p => ramp_le K p u)
    ((mass_series K (by norm_num : (1:ℝ) < 2)).summable.mul_right _)

theorem prime_nonneg (u : ℝ) : 0 ≤ prime K u := tsum_nonneg fun p => ramp_nonneg K p u

theorem prime_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, prime K u ≤ C * Real.exp (2*u) := by
  have hm := mass_series K (by norm_num : (1:ℝ) < 2)
  refine ⟨_, hm.tsum_eq ▸ tsum_nonneg (Newton.mass_pos K 2), fun u => ?_⟩
  exact (ramp_sum K u).tsum_le_tsum (fun p => ramp_le K p u) (hm.summable.mul_right _)
    |>.trans_eq (hm.mul_right _).tsum_eq

theorem measurable_prime : Measurable (prime K) := by
  unfold prime
  exact Measurable.tsum (fun p => (show Continuous (ramp K p) by unfold ramp; fun_prop).measurable)

theorem norm_le {x u c : ℝ} (hx : 0 ≤ x) (hb : x ≤ c * Real.exp (2*u)) (s : ℂ) :
    ‖(x : ℂ) * Complex.exp (-(s*u))‖ ≤ c * Real.exp ((2-s.re)*u) := by
  rw [norm_mul, Complex.norm_of_nonneg hx, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    sub_mul, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem prime_integrable {s : ℂ} (hs : 3 < s.re) :
    IntegrableOn (fun u : ℝ => (prime K u : ℂ) * Complex.exp (-(s*u))) (Ioi 0) := by
  obtain ⟨C,_,hb⟩ := prime_bound K
  have hi := (integrableOn_exp_mul_Ioi (show 2-s.re < 0 by linarith) 0).const_mul C
  apply Integrable.mono' hi
  · have := measurable_prime K
    exact (show Measurable (fun u : ℝ => (prime K u : ℂ) * Complex.exp (-(s*u))) by fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => norm_le (prime_nonneg K u) (hb u) s

theorem integral_ramp {s : ℂ} (hs : 3 < s.re) (p : Newton.Powers K) :
    (∫ u : ℝ in Ioi 0, (ramp K p u : ℂ) * Complex.exp (-(s*u))) =
      -powerTerm (primeIdealNorm K) (fun _ => 1) s p / (s*(s-1)) := by
  let r := Newton.rate K p
  let L : ℂ := Real.log (primeIdealNorm K p.1)
  have ha : (1-s).re < 0 := by simp; linarith
  have hb : (-s).re < 0 := by simp; linarith
  have e : (fun u : ℝ => (ramp K p u : ℂ) * Complex.exp (-(s*u))) =
      (Ioi r).indicator (fun u : ℝ => L * (Complex.exp (-(r : ℂ)) *
        Complex.exp ((1-s)*u) - Complex.exp (-s*u))) := by
    funext u
    by_cases h : r < u
    · rw [indicator_of_mem (show u ∈ Ioi r from h)]
      unfold ramp
      rw [max_eq_left (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h.le))),
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_sub,
        Complex.ofReal_one, ← Complex.exp_add, mul_assoc, sub_mul, one_mul, ← Complex.exp_add,
        neg_mul]
      dsimp [L,r]
      ring_nf
    · rw [indicator_of_notMem (show u ∉ Ioi r from h)]
      unfold ramp
      rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_of_not_gt h))))]
      simp
  rw [e, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (Newton.rate_pos K p),
    integral_const_mul, integral_sub ((integrableOn_exp_mul_complex_Ioi ha r).const_mul _)
    (integrableOn_exp_mul_complex_Ioi hb r), integral_const_mul,
    integral_exp_mul_complex_Ioi ha, integral_exp_mul_complex_Ioi hb]
  have hp := Newton.power_eq K 0 (-s) p
  simp only [Complex.ofReal_zero, zero_sub, neg_neg, Newton.mass, neg_zero, zero_mul,
    Real.exp_zero, mul_one] at hp
  rw [hp, ← mul_div_assoc, mul_neg, ← Complex.exp_add,
    show -(r:ℂ)+(1-s)*r = -s*r by ring]
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have ho : s ≠ 1 := by rintro rfl; norm_num at hs
  dsimp [r,L]
  field_simp [sub_ne_zero.mpr ho.symm, sub_ne_zero.mpr ho]
  ring

theorem prime_integral {s : ℂ} (hs : 3 < s.re) :
    (∫ u : ℝ in Ioi 0, (prime K u : ℂ) * Complex.exp (-(s*u))) =
      -logDeriv (dedekindZeta K) s / (s*(s-1)) := by
  have he := (ne_zero_and_hasSum_logDeriv (primeIdealNorm K) (fun _ => 1)
    (one_lt_primeIdealNorm K) (fun _ => (norm_one (α:=ℂ)).le) (Newton.prime_sum K)
    (dedekindZeta K) (fun _ hy => Newton.euler K hy) (show 1 < s.re by linarith)).2.neg
  have hm := mass_series K (by norm_num : (1:ℝ) < 2)
  have h : HasSum (fun p : Newton.Powers K =>
      ∫ u : ℝ in Ioi 0, (ramp K p u : ℂ) * Complex.exp (-(s*u)))
      (∫ u : ℝ in Ioi 0, (prime K u : ℂ) * Complex.exp (-(s*u))) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun p (u : ℝ) => (ramp K p u : ℂ) * Complex.exp (-(s*u)))
      (fun p u => Newton.mass K 2 p * Real.exp ((2-s.re)*u)) ?_ ?_ ?_ ?_ ?_
    · intro p
      apply Continuous.aestronglyMeasurable
      unfold ramp
      fun_prop
    · exact fun p => Filter.Eventually.of_forall fun u =>
        norm_le (ramp_nonneg K p u) (ramp_le K p u) s
    · exact Filter.Eventually.of_forall fun _ => hm.summable.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrableOn_exp_mul_Ioi (show 2-s.re < 0 by linarith) 0).const_mul _
    · exact Filter.Eventually.of_forall fun u =>
        (Complex.hasSum_ofReal.mpr (ramp_sum K u).hasSum).mul_right _
  simp_rw [integral_ramp K hs] at h
  exact h.unique (he.div_const _)

#print axioms measurable_prime
#print axioms prime_nonneg
#print axioms prime_bound
#print axioms prime_integrable
#print axioms prime_integral
end XiIdeal

noncomputable section
namespace FieldTarget.NewtonReview.Xi
open NumberField ArtinPrimitiveRootsConjecture SquareTest SquareTest.SpectralReview
open XiTail XiIdeal Filter Topology
set_option maxHeartbeats 1500000
variable (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ}

theorem kappaReal (hF : Differentiable ℂ F)
    (he : ∀ z : ℂ, 1 < z.re → F z = (z-1)*dedekindZeta K z) :
    (((1+logDeriv F 1).re:ℝ):ℂ) = 1+logDeriv F 1 := by
  have hh : AnalyticAt ℂ (logDeriv F) 1 :=
    (hF.deriv.analyticAt _).div (hF.analyticAt _) (PrimeEdge.closed_right K hF he (by simp))
  have ht : Tendsto (fun a : ℝ => (logDeriv F a).im) (𝓝[>] 1)
      (𝓝 (logDeriv F 1).im) := by
    have ht₀ : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[>] 1) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi 1))
    exact (Complex.continuous_im.tendsto _).comp (hh.continuousAt.tendsto.comp ht₀)
  have hz : (logDeriv F 1).im = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with a ha
    have e := (Newton.from_series (L:=fun z => -logDeriv F (a-z))
      (c:=fun n => (Newton.error K a n:ℂ)) (Newton.expansion K hF he ha)).2 0
    rw [Newton.coeff_zero,sub_zero] at e
    symm
    simpa using congrArg Complex.im e.symm
  apply Complex.ext <;> simp [hz]

theorem compensatedSeries (hF : Differentiable ℂ F)
    (he : ∀ z : ℂ, 1 < z.re → F z = (z-1)*dedekindZeta K z)
    {a : ℝ} (ha : 1000 ≤ a) :
    Series F 0 a (fun n => (moment (adjust (prime K) (1+logDeriv F 1).re) a n : ℂ)) := by
  have ha' : 0 < a-1 := by linarith
  obtain ⟨C,_,hC⟩ := prime_bound K
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1), geomTwo ha',
    Newton.geom ha' (1+logDeriv F 1).re] with z hz h₂ h₁
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hs : 3 < ((a:ℂ)-z).re := by
    simp only [Complex.sub_re,Complex.ofReal_re]
    linarith [Complex.re_le_norm z]
  have h := positiveSeries (prime K) (measurable_prime K) (prime_nonneg K) hC ha hz
  rw [prime_integral K hs] at h
  have hn : (a:ℂ)-z ≠ 1 := by intro e; rw [e] at hs; norm_num at hs
  have hn₀ : (a:ℂ)-z ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  have hn₁ := sub_ne_zero.mpr hn
  have hp := Newton.pole_removed K hF he (show 1 < ((a:ℂ)-z).re by linarith)
  have hr := (h.sub h₂).add h₁
  rw [kappaReal K hF he,Complex.ofReal_sub,Complex.ofReal_one,
      show (a:ℂ)-1-z = a-z-1 by ring] at hr
  have hid : H F 0 (a-z) = -logDeriv (dedekindZeta K) (a-z) / ((a-z)*(a-z-1)) -
      1 / (a-z-1)^2 + (1+logDeriv F 1)/(a-z-1) := by
    rw [formula _ hn,show -logDeriv (dedekindZeta K) (a-z) =
      -logDeriv F (a-z) + 1/(a-z-1) from sub_eq_iff_eq_add.mp hp.symm]
    field_simp
    ring
  rw [hid]
  refine hr.congr_fun fun n => ?_
  rw [adjustMoment _ (measurable_prime K) (prime_nonneg K) hC ha]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,add_mul,sub_mul]

#print axioms kappaReal
#print axioms compensatedSeries

def kappa : ℝ := (1 + logDeriv (PaintBlock.entire_solution K).choose 1).re
def discrepancy : ℝ → ℝ := adjust (prime K) (kappa K)
def UpperWindows : Prop :=
  ∀ θ : ℝ, 1/2 < θ → θ < 1 → Windows (discrepancy K) θ

theorem fromWindows (h : UpperWindows K) : MomentCriterion K := by
  let f := (PaintBlock.entire_solution K).choose
  obtain ⟨hf,he⟩ := (PaintBlock.entire_solution K).choose_spec
  refine ⟨f,hf,he,?_⟩
  intro θ ht ht' L
  let a := max 1000 L + 1
  have ha : 1000 ≤ a := by dsimp [a]; linarith [le_max_left (1000:ℝ) L]
  have hl : L < a := by dsimp [a]; linarith [le_max_right (1000:ℝ) L]
  obtain ⟨C,hC,hg⟩ := prime_bound K
  exact ⟨a,hl,moment (discrepancy K) a,compensatedSeries K hf he ha,
    orders ha ht ht' (add_nonneg hC (abs_nonneg (kappa K))) (adjustBound (kappa K) hg) (h θ ht ht')⟩

theorem windowField (h : UpperWindows K) : DedekindZetaRH K :=
  field K (fromWindows K h)
theorem windowMatrices (h : UpperWindows K) : ∀ n, (freshMatrix K n).PosSemidef :=
  matrices K (fromWindows K h)
theorem windowERH (h : ∀ (L : Type) [Field L] [NumberField L], UpperWindows L) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  allFields fun L _ _ => fromWindows L (h L)

#print axioms fromWindows
#print axioms windowField
#print axioms windowMatrices
#print axioms windowERH
end FieldTarget.NewtonReview.Xi
end
