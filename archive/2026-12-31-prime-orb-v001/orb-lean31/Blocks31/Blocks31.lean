import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PrimeOrb.Block31
open MeasureTheory Filter Set Real
noncomputable section

def W (V : ℝ → ℝ) (σ u : ℝ) := exp (-σ*u) * max (V u) 0

theorem compactWeight {V : ℝ → ℝ} (h : LocallyIntegrableOn V (Ici 0))
    (σ t d : ℝ) (ht : 0 ≤ t) : IntegrableOn (W V σ) (Icc t (t+d)) := by
  have hv := h.integrableOn_compact_subset
    (show Icc t (t+d) ⊆ Ici 0 from fun _ hx => ht.trans hx.1) isCompact_Icc
  have hp : IntegrableOn (fun x => max (V x) 0) (Icc t (t+d)) := Integrable.pos_part hv
  exact IntegrableOn.continuousOn_mul
    (show ContinuousOn (fun x => exp (-σ*x)) (Icc t (t+d)) by fun_prop) hp isCompact_Icc

theorem blockBound {V : ℝ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    {t d b σ B : ℝ} (hd : 0 < d)
    (hw : IntegrableOn (W V σ) (Icc t (t+d)))
    (hi : IntegrableOn (fun u => (max (V u) 0)^j) (Ioc t (t+d)))
    (hb : (∫ u in Ioc t (t+d), (max (V u) 0)^j) ≤ exp (j*b*t)*B) :
    (∫ u in Icc t (t+d), ‖W V σ u‖) ≤ exp (|σ| *d)*exp ((b-σ)*t)*(d+B) := by
  let a := exp (|σ| *d)*exp ((b-σ)*t)
  have ha : 0 < a := by unfold a; positivity
  let g (u : ℝ) := (max (V u) 0)^j
  have hg : IntegrableOn g (Ioc t (t+d)) := hi
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc t (t+d)) :=
    (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_Icc_eq_integral_Ioc]
  refine le_trans (integral_mono_ae ((hw.mono_set Ioc_subset_Icc_self).norm)
    ((h1.add (hg.const_mul (exp (-(j*b*t))))).const_mul a) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change ‖W V σ u‖ ≤ a * (1 + exp (-(j*b*t))*g u)
    have he : exp (-σ*u) ≤ a * exp (-(b*t)) := by
      unfold a
      rw [← exp_add,← exp_add,exp_le_exp]
      have hx := mul_le_mul_of_nonneg_right (neg_le_abs σ) (sub_nonneg.mpr hu.1.le)
      nlinarith [mul_le_mul_of_nonneg_left (show u-t ≤ d by linarith [hu.2]) (abs_nonneg σ)]
    let z := exp (-(b*t)) * max (V u) 0
    have hz : 0 ≤ z := mul_nonneg (exp_pos _).le (le_max_right _ _)
    have hz' : z ≤ 1+z^j := by
      rcases le_total z 1 with h|h
      · exact h.trans (le_add_of_nonneg_right (pow_nonneg hz _))
      · exact (show z ≤ z^j by simpa using pow_le_pow_right₀ h hj).trans
          (le_add_of_nonneg_left zero_le_one)
    have eq : z^j = exp (-(j*b*t))*g u := by
      unfold z g
      rw [mul_pow,← exp_natCast_mul]
      ring_nf
    rw [eq] at hz'
    rw [W,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (le_max_right _ _))]
    exact (mul_le_mul_of_nonneg_right he (le_max_right _ _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz' ha.le)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add h1 (hg.const_mul _),integral_const_mul,
      setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : t ≤ t+d),smul_eq_mul,mul_one]
    have hq := mul_le_mul_of_nonneg_left hb (exp_pos (-(j*b*t))).le
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hq
    rw [show t+d-t=d by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) ha.le

theorem weighted {V : ℝ → ℝ} (hv : LocallyIntegrableOn V (Ici 0))
    {j : ℕ} (hj : 1 ≤ j) {β C k d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ t : ℝ in atTop,
      IntegrableOn (fun u => (max (V u) 0)^j) (Ioc t (t+d)) ∧
      (∫ u in Ioc t (t+d), (max (V u) 0)^j) ≤ C * exp (j*(β-1)*t) * t^k)
    (σ : ℝ) (hs : β-1 < σ) : IntegrableOn (W V σ) (Ici 0) := by
  let b := β-1
  let r := (σ-b)/2
  have hr : 0 < r := by unfold r b; linarith
  let t (n : ℕ) := (n:ℝ)*d
  let s (n : ℕ) := Icc (t n) (t n+d)
  have ht (n : ℕ) : 0 ≤ t n := by unfold t; positivity
  have hi : ∀ n, IntegrableOn (W V σ) (s n) :=
    fun n => compactWeight hv σ _ _ (ht n)
  have hu : Ici (0:ℝ) ⊆ ⋃ n, s n := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌊x/d⌋₊,?_,?_⟩
    · exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
    · have he := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))
      unfold t
      linarith
  refine (integrableOn_iUnion_of_summable_integral_norm hi ?_).mono_set hu
  have hq : exp (-r*d) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  apply ((summable_geometric_of_lt_one (exp_pos _).le hq).mul_left
    (exp (|σ| *d)*(d+ |C|))).of_norm_bounded_eventually_nat
  have htend : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hm := (isLittleO_rpow_exp_pos_mul_atTop k hr).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [htend.eventually h,htend.eventually hm] with n hn hn'
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hb : (∫ u in Ioc (t n) (t n+d), (max (V u) 0)^j) ≤
      exp (j*b*t n)*(|C| * exp (r*t n)) := by
    refine hn.2.trans ?_
    change ‖(t n)^k‖ ≤ 1 * ‖exp (r*t n)‖ at hn'
    rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hn'
    rw [mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self C)
      ((le_abs_self _).trans hn') (Real.rpow_nonneg (ht n) _) (abs_nonneg C)) (exp_pos _).le
  refine (blockBound hj hd (hi n) hn.1 hb).trans ?_
  have he : 1 ≤ exp (r*t n) := one_le_exp_iff.mpr (mul_nonneg hr.le (ht n))
  calc
    _ ≤ exp (|σ| *d)*exp ((b-σ)*t n)*((d+ |C|)*exp (r*t n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ = _ := by
      rw [show exp (|σ| *d)*exp ((b-σ)*t n)*((d+ |C|)*exp (r*t n)) =
        exp (|σ| *d)*(d+ |C|)*(exp ((b-σ)*t n)*exp (r*t n)) by ring,
        ← exp_add,← exp_natCast_mul]
      unfold t r
      ring_nf

/-- WindowChoice §26.2, with the original measure dx/x. -/
theorem dyadic {V : ℝ → ℝ} (hv : LocallyIntegrableOn V (Ici 0))
    {j : ℕ} (hj : 1 ≤ j) {β C k : ℝ}
    (h : ∀ᶠ Z : ℝ in atTop,
      IntegrableOn (fun x => (max (V (log x)) 0)^j / x) (Ioc Z (2*Z)) ∧
      (∫ x in Ioc Z (2*Z), (max (V (log x)) 0)^j / x) ≤
        C * Z^(-(j:ℝ)*(1-β)) * (log Z)^k)
    (σ : ℝ) (hs : β-1 < σ) :
    IntegrableOn (fun u => exp (-σ*u)*max (V u) 0) (Ici 0) := by
  refine weighted hv hj (β:=β) (C:=C) (k:=k) (log_pos (by norm_num : (1:ℝ)<2)) ?_ σ hs
  filter_upwards [tendsto_exp_atTop.eventually h] with t ht
  let f (x : ℝ) := (max (V (log x)) 0)^j / x
  have eq : (fun u => exp u • f (exp u)) = (fun u => (max (V u) 0)^j) := by
    funext u
    unfold f
    rw [smul_eq_mul,log_exp,mul_div_cancel₀ _ (exp_pos u).ne']
  have im : exp '' Ioc t (t+log 2) = Ioc (exp t) (2*exp t) := by
    rw [image_exp_Ioc,exp_add,exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  have hd : ∀ x ∈ Ioc t (t+log 2), HasDerivWithinAt exp (exp x) (Ioc t (t+log 2)) x :=
    fun x _ => (hasDerivAt_exp x).hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioc hd (exp_strictMono.monotone.monotoneOn _) f
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioc hd (exp_strictMono.monotone.monotoneOn _) f
  rw [im,eq] at hi he
  refine ⟨hi.mp ht.1,?_⟩
  rw [← he]
  refine ht.2.trans_eq ?_
  rw [log_exp,Real.rpow_def_of_pos (exp_pos _),log_exp]
  ring_nf

#print axioms dyadic
#print axioms compactWeight
#print axioms blockBound
#print axioms weighted
end
end PrimeOrb.Block31

