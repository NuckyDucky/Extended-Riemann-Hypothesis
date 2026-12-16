import LiuParity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Liu's parity kernel, integrated one complete pair of jumps at a time.
The logarithmic intervals are half-open, including the left endpoint.
The unnormalized integral already converges for positive real part. -/
noncomputable section
namespace FieldTarget.LiuAverage
open MeasureTheory Filter Topology Finset

def parityStep (x : ℝ) : ℂ := ((⌊Real.exp x⌋₊ % 2 : ℕ) : ℂ)

def liuKernel (x : ℝ) : ℂ :=
  (Real.exp (-x) : ℂ) * parityStep x / (Real.log 2 : ℂ)

def parityIntegrand (w : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-w * x) * parityStep x

def parityIntegral (w : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0:ℝ), parityIntegrand w x

def parityCut (n : ℕ) : ℝ := Real.log ((n:ℝ)+1)

def parityPair (w : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (-w * parityCut (2*n)) - Complex.exp (-w * parityCut (2*n+1))

theorem parityStep_neg {x : ℝ} (hx : x < 0) : parityStep x = 0 := by
  have he : ⌊Real.exp x⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr hx)
  simp [parityStep, he]

theorem parityStep_measurable : Measurable parityStep :=
  (measurable_of_countable (fun n : ℕ => ((n % 2 : ℕ) : ℂ))).comp
    Real.continuous_exp.measurable.nat_floor

theorem parityStep_norm (x : ℝ) : ‖parityStep x‖ ≤ 1 := by
  unfold parityStep
  rw [Complex.norm_natCast]
  exact_mod_cast (show ⌊Real.exp x⌋₊ % 2 ≤ 1 by omega)

theorem parityIntegrable {w : ℂ} (h : 0 < w.re) :
    IntegrableOn (parityIntegrand w) (Set.Ioi (0:ℝ)) := by
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0).mono'
  · exact ((show Continuous (fun x : ℝ => Complex.exp (-w * x)) by
      fun_prop).measurable.mul parityStep_measurable).aestronglyMeasurable
  · filter_upwards with x
    rw [parityIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (parityStep_norm x)

theorem parityCut_zero : parityCut 0 = 0 := by simp [parityCut]

theorem parityCut_mono : Monotone parityCut := by
  intro m n h
  exact Real.log_le_log (by positivity) (by gcongr)

theorem parityCut_nonneg (n : ℕ) : 0 ≤ parityCut n :=
  parityCut_zero ▸ parityCut_mono (Nat.zero_le n)

theorem parityStep_on {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (parityCut n) (parityCut (n+1))) :
    parityStep x = (((n+1) % 2 : ℕ) : ℂ) := by
  have ha := (Real.log_le_iff_le_exp (show (0:ℝ) < n+1 by positivity)).mp hx.1
  have hb := (Real.lt_log_iff_exp_lt (show (0:ℝ) < ((n+1:ℕ):ℝ)+1 by positivity)).mp hx.2
  have h : ⌊Real.exp x⌋₊ = n+1 :=
    (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨by simpa using ha, hb⟩
  rw [parityStep,h]

theorem parityInterval {w : ℂ} (h : 0 < w.re) {m n : ℕ} (hmn : m ≤ n) :
    IntervalIntegrable (parityIntegrand w) volume (parityCut m) (parityCut n) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (parityCut_mono hmn)).mpr
    ((parityIntegrable h).mono_set fun _ hx => lt_of_le_of_lt (parityCut_nonneg _) hx.1)

theorem parity_single {w : ℂ} (h : 0 < w.re) (m : ℕ) :
    (∫ x in parityCut m..parityCut (m+1), parityIntegrand w x) =
      (Complex.exp (-w * parityCut (m+1)) - Complex.exp (-w * parityCut m)) /
        (-w) * (((m+1)%2 : ℕ):ℂ) := by
  have hw : w ≠ 0 := by intro e; simp [e] at h
  rw [← integral_exp_mul_complex (neg_ne_zero.mpr hw), ← intervalIntegral.integral_mul_const]
  have hm := parityCut_mono (Nat.le_succ m)
  rw [intervalIntegral.integral_of_le hm,intervalIntegral.integral_of_le hm,
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  rw [parityIntegrand,parityStep_on hx]

theorem parity_pair {w : ℂ} (h : 0 < w.re) (n : ℕ) :
    w * (∫ x in parityCut (2*n)..parityCut (2*(n+1)), parityIntegrand w x) =
      parityPair w n := by
  have hw : w ≠ 0 := by intro e; simp [e] at h
  rw [show 2*(n+1) = 2*n+1+1 by omega,
    ← intervalIntegral.integral_add_adjacent_intervals
      (parityInterval h (Nat.le_succ _)) (parityInterval h (Nat.le_succ _)),
    parity_single h,parity_single h,show (2*n+1)%2 = 1 by omega,
    show (2*n+1+1)%2 = 0 by omega, Nat.cast_one, Nat.cast_zero,mul_zero,
    add_zero,mul_one,parityPair]
  field_simp
  ring

theorem parity_prefix {w : ℂ} (h : 0 < w.re) (N : ℕ) :
    ∑ n ∈ range N, parityPair w n =
      w * ∫ x in 0..parityCut (2*N), parityIntegrand w x := by
  induction N with
  | zero => simp [parityCut_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, ← parity_pair h, ← mul_add]
    have h0 := parityInterval h (Nat.zero_le (2*n))
    rw [parityCut_zero] at h0
    rw [intervalIntegral.integral_add_adjacent_intervals h0
      (parityInterval h (show 2*n ≤ 2*(n+1) by omega))]

theorem parity_limit {w : ℂ} (h : 0 < w.re) :
    Tendsto (fun N => ∑ n ∈ range N, parityPair w n) atTop (𝓝 (w * parityIntegral w)) := by
  have he : Tendsto (fun n : ℕ => parityCut (2*n)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
      (f := fun n : ℕ => ((2*n : ℕ):ℝ) + 1)
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  simp_rw [parity_prefix h]
  exact tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0 (parityIntegrable h) he)

def liuTransform (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0:ℝ), Complex.exp (-z * x) * liuKernel x

theorem liuTransform_eq (w : ℂ) :
    liuTransform (w-1) = parityIntegral w / (Real.log 2 : ℂ) := by
  rw [liuTransform,parityIntegral,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [liuKernel, parityIntegrand, Complex.ofReal_exp, Complex.ofReal_neg,
    mul_div_assoc', ← mul_assoc, ← Complex.exp_add]
  congr 3
  ring

theorem parity_step_div (x : ℝ) {d : ℕ} (hd : d ≠ 0) :
    parityStep (x - Real.log d) = (((⌊Real.exp x⌋₊ / d) % 2 : ℕ):ℂ) := by
  rw [parityStep,Real.exp_sub,Real.exp_log (by positivity),Nat.floor_div_natCast]

open ArithmeticFunction

theorem liu_convolution (x : ℝ) :
    (∑ d ∈ range (⌊Real.exp x⌋₊+1),
      ((vonMangoldt d:ℂ) / d) * liuKernel (x - Real.log d)) =
      (Real.exp (-x):ℂ) * (Real.log (LiuParity.Q ⌊Real.exp x⌋₊) : ℂ) /
        (Real.log 2 : ℂ) := by
  rw [LiuParity.qlog, ← LiuParity.liu_eq, LiuParity.track,Complex.ofReal_sum,
    Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · simp [hd]
  rw [liuKernel,parity_step_div _ hd,neg_sub,Real.exp_sub,
    Real.exp_log (by positivity),Real.exp_neg, Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_inv,nsmul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.parity_prefix
#print axioms FieldTarget.LiuAverage.parity_limit
#print axioms FieldTarget.LiuAverage.liuTransform_eq
#print axioms FieldTarget.LiuAverage.liu_convolution
