import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace CylinderBand.Dual

open Real Set MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

private def prefixSum {ι : Type*} (S : Finset ι) (q w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ S, if q i ≤ x then w i else 0

variable {ι : Type*} (S : Finset ι) (q w : ι → ℝ) (c : ℝ)

/-- Closed finite prefix with its linear drift in the log coordinate. -/
def F (x : ℝ) : ℝ := prefixSum S q w x - c * x

/-- Reciprocal-measure prefix with jumps scaled by their event locations. -/
def P (x : ℝ) : ℝ := prefixSum S q (fun i => exp (q i) * w i) x - c * exp x

def D (x : ℝ) : ℝ := exp x * F S q w c x - P S q w c x

def weightedEnergy (a b z : ℝ) : ℝ :=
  ∫ x in Icc a b, exp x * (F S q w c x - z)^2

def dualEnergy (a b y : ℝ) : ℝ :=
  ∫ x in Icc a b, exp (-x) * (P S q w c x - y)^2

private def pulse (r v x : ℝ) : ℝ := v * max (exp x - exp r) 0

theorem pulse_right (r v x : ℝ) :
    HasDerivWithinAt (pulse r v) (if r ≤ x then exp x * v else 0) (Ioi x) x := by
  by_cases h : r ≤ x
  · simp only [ite_eq_left h]
    have hd := ((Real.hasDerivAt_exp x).sub_const (exp r)).const_mul v
    have he (t : ℝ) (ht : x ≤ t) : pulse r v t = v * (exp t - exp r) := by
      rw [pulse, max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr (h.trans ht)))]
    rw [mul_comm (exp x) v]
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun t ht => he t ht.le) (he x le_rfl)
  · simp only [ite_eq_right h]
    have hlt := lt_of_not_ge h
    have he (t : ℝ) (ht : t < r) : pulse r v t = 0 := by
      rw [pulse, max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr ht.le)), mul_zero]
    exact (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds |>.mono fun t ht => he t ht)
      (he x hlt)

theorem D_eq (x : ℝ) :
    D S q w c x = (∑ i ∈ S, pulse (q i) (w i) x) + c * (exp x * (1-x)) := by
  unfold D F P prefixSum
  rw [mul_sub, Finset.mul_sum]
  have h (i : ι) :
      exp x * (if q i ≤ x then w i else 0) -
          (if q i ≤ x then exp (q i) * w i else 0) = pulse (q i) (w i) x := by
    by_cases hi : q i ≤ x
    · simp only [ite_eq_left hi, pulse, max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr hi))]
      ring
    · simp [hi, pulse, max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr (le_of_not_ge hi)))]
  have hs := Finset.sum_congr (s₁ := S) rfl (fun i _ => h i)
  rw [Finset.sum_sub_distrib] at hs
  rw [← hs]
  ring

theorem D_continuous : Continuous (D S q w c) := by
  rw [funext (D_eq S q w c)]
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => by unfold pulse; fun_prop
  · exact continuous_const.mul (Real.continuous_exp.mul (continuous_const.sub continuous_id))

theorem D_right (x : ℝ) :
    HasDerivWithinAt (D S q w c) (exp x * F S q w c x) (Ioi x) x := by
  have hsum := HasDerivWithinAt.fun_sum (u := S) (fun i _ => pulse_right (q i) (w i) x)
  have hcenter := (((Real.hasDerivAt_exp x).mul ((hasDerivAt_const x (1 : ℝ)).sub
    (hasDerivAt_id x))).const_mul c).hasDerivWithinAt (s := Ioi x)
  convert hsum.add hcenter using 1
  · funext t
    exact D_eq S q w c t
  · simp only [F, prefixSum, mul_sub, Finset.mul_sum, Pi.sub_apply, id_eq]
    have h (i : ι) :
        exp x * (if q i ≤ x then w i else 0) = (if q i ≤ x then exp x * w i else 0) := by
      split <;> simp_all
    simp_rw [h]
    ring

theorem prefix_measurable (v : ι → ℝ) : Measurable (prefixSum S q v) := by
  unfold prefixSum
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have he : (fun x => if q i ≤ x then v i else 0) = (Ici (q i)).indicator (fun _ => v i) := by
    funext x
    by_cases hx : x ∈ Ici (q i)
    · rw [Set.indicator_of_mem hx, ite_eq_left (show q i ≤ x from hx)]
    · rw [Set.indicator_of_notMem hx, ite_eq_right (show ¬ q i ≤ x from hx)]
  rw [he]
  exact measurable_const.indicator measurableSet_Ici

theorem prefix_abs (v : ι → ℝ) (x : ℝ) :
    |prefixSum S q v x| ≤ ∑ i ∈ S, |v i| := by
  unfold prefixSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : q i ≤ x <;> simp [h]

theorem product_integrable {a b : ℝ} (g H : ℝ → ℝ) (k : ℕ) (C : ℝ)
    (hg : Continuous g) (hH : Measurable H) (hC : ∀ x ∈ Icc a b, |H x| ≤ C) :
    IntegrableOn (fun x => g x * (H x)^k) (Icc a b) := by
  have hcont : Continuous (fun x => |g x| * C^k) := by fun_prop
  have hInt : IntegrableOn (fun x => |g x| * C^k) (Icc a b) := hcont.continuousOn.integrableOn_Icc
  refine hInt.mono' ((hg.measurable.mul (hH.pow_const k)).aestronglyMeasurable) ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hC x hx) _) (abs_nonneg _)

theorem centered_integrable {a b : ℝ} (z y : ℝ) (k : ℕ) :
    IntegrableOn (fun x => exp x * (F S q w c x - z)^k) (Icc a b) ∧
    IntegrableOn (fun x => exp (-x) * (P S q w c x - y)^k) (Icc a b) := by
  have hm := prefix_measurable S q w
  have hn := prefix_measurable S q (fun i => exp (q i) * w i)
  constructor
  · refine product_integrable exp _ k
      ((∑ i ∈ S, |w i|) + |c| * (|a|+|b|) + |z|) continuous_exp ?_ ?_
    · unfold F
      fun_prop
    · intro x hx
      have h : |x| ≤ |a|+|b| := by
        have ha := neg_abs_le a
        have hb := le_abs_self b
        have ha' := abs_nonneg a
        have hb' := abs_nonneg b
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      unfold F
      calc
        |_ - z| ≤ |prefixSum S q w x - c*x| + |z| :=  abs_sub _ _
        _ ≤ (∑ i ∈ S, |w i|) + |c| * (|a|+|b|) + |z| :=  by
          apply add_le_add_left
          exact (abs_sub _ _).trans
            (add_le_add (prefix_abs S q w x) (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  · refine product_integrable (fun x => exp (-x)) _ k
      ((∑ i ∈ S, |exp (q i) * w i|) + |c| * exp b + |y|) (by fun_prop) ?_ ?_
    · unfold P
      fun_prop
    · intro x hx
      unfold P
      calc
        |_ - y| ≤ |prefixSum S q (fun i => exp (q i) * w i) x - c*exp x| + |y| := abs_sub _ _
        _ ≤ (∑ i ∈ S, |exp (q i)*w i|) + |c| * exp b + |y| := by
          apply add_le_add_left
          exact (abs_sub _ _).trans (by
            rw [abs_mul, abs_of_pos (exp_pos x)]
            exact add_le_add (prefix_abs S q _ x) (mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr hx.2) (abs_nonneg _)))

private def shifted (z y x : ℝ) : ℝ := D S q w c x - exp x * z + y

theorem shifted_right (z y x : ℝ) :
    HasDerivWithinAt (shifted S q w c z y) (exp x * (F S q w c x-z)) (Ioi x) x := by
  convert ((D_right S q w c x).sub
    (((Real.hasDerivAt_exp x).mul_const z).hasDerivWithinAt (s := Ioi x))).add_const y using 1
  · rfl
  · ring

/-- For arbitrary independent offsets, the difference is an exact endpoint term. -/
theorem boundary_identity {a b : ℝ} (hab : a ≤ b) (z y : ℝ) :
    weightedEnergy S q w c a b z - dualEnergy S q w c a b y =
      exp (-b) * (D S q w c b - exp b*z + y)^2 -
        exp (-a) * (D S q w c a - exp a*z + y)^2 := by
  let H := shifted S q w c z y
  have hc : Continuous H := by
    change Continuous (fun t => D S q w c t - exp t * z + y)
    have hd := D_continuous S q w c
    fun_prop
  have hd (x : ℝ) : HasDerivWithinAt (fun t => exp (-t) * (H t)^2)
      (exp x * (F S q w c x-z)^2 - exp (-x) * (P S q w c x-y)^2) (Ioi x) x := by
    have he : HasDerivWithinAt (fun t => exp (-t)) (exp (-x) * (-1)) (Ioi x) x :=
      (((hasDerivAt_id x).neg).exp).hasDerivWithinAt
    have hs := shifted_right S q w c z y x
    rw [show (fun t => exp (-t) * (H t)^2) = (fun t => exp (-t) * (H t * H t)) by
      funext t; rw [pow_two]]
    convert he.mul (hs.mul hs) using 1
    simp only [Pi.mul_apply, shifted, D, exp_neg]
    field_simp
    ring
  obtain ⟨hI, hJ⟩ := centered_integrable S q w c (a := a) (b := b) z y 2
  have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le hab (by simp)).mpr (hI.sub hJ)
  have hf := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (show ContinuousOn (fun t => exp (-t) * (H t)^2) (Icc a b) from
      (show Continuous (fun t => exp (-t) * (H t)^2) by fun_prop).continuousOn)
    (fun x _ => hd x) hg
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, integral_sub hI hJ] at hf
  exact hf

theorem weighted_le_dual {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    ∃ z, weightedEnergy S q w c a b z ≤ dualEnergy S q w c a b y := by
  let z := (D S q w c b + y) / exp b
  refine ⟨z, sub_nonpos.mp ?_⟩
  rw [boundary_identity S q w c hab]
  have hz : D S q w c b - exp b*z + y = 0 := by
    dsimp [z]
    field_simp
    ring
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (exp_nonneg _) (sq_nonneg _))

theorem dual_le_weighted {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    ∃ y, dualEnergy S q w c a b y ≤ weightedEnergy S q w c a b z := by
  let y := exp a*z - D S q w c a
  refine ⟨y, sub_nonneg.mp ?_⟩
  rw [boundary_identity S q w c hab]
  have hy : D S q w c a - exp a*z + y = 0 := by dsimp [y]; ring
  rw [hy, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
  exact mul_nonneg (exp_nonneg _) (sq_nonneg _)

/-- The first weighted moment is the change in D. -/
theorem weighted_first_moment {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, exp x * F S q w c x) = D S q w c b - D S q w c a := by
  have hI : IntegrableOn (fun x => exp x * F S q w c x) (Icc a b) := by
    simpa only [sub_zero, pow_one] using (centered_integrable S q w c (a := a) (b := b) 0 0 1).1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (D_continuous S q w c).continuousOn (fun x _ => D_right S q w c x)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hI)

/-- The first dual moment is the change in exp(-x) D x. -/
theorem dual_first_moment {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, exp (-x) * P S q w c x) =
      exp (-b) * D S q w c b - exp (-a) * D S q w c a := by
  have hc : Continuous (fun x => exp (-x) * D S q w c x) := by
    have h := D_continuous S q w c
    fun_prop
  have hd (x : ℝ) : HasDerivWithinAt (fun t => exp (-t) * D S q w c t)
      (exp (-x) * P S q w c x) (Ioi x) x := by
    have he : HasDerivWithinAt (fun t => exp (-t)) (exp (-x) * (-1)) (Ioi x) x :=
      (((hasDerivAt_id x).neg).exp).hasDerivWithinAt
    convert he.mul (D_right S q w c x) using 1
    unfold D
    ring
  have hI : IntegrableOn (fun x => exp (-x) * P S q w c x) (Icc a b) := by
    simpa only [sub_zero, pow_one] using (centered_integrable S q w c (a := a) (b := b) 0 0 1).2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hc.continuousOn
    (fun x _ => hd x) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hI)

/-- The two explicit minimizers attain the same energy. -/
theorem common_minimizers {a b : ℝ} (hab : a < b) :
    let z := (D S q w c b - D S q w c a) / (exp b - exp a)
    let y := exp a * z - D S q w c a
    weightedEnergy S q w c a b z = dualEnergy S q w c a b y ∧
      (∀ z', weightedEnergy S q w c a b z ≤ weightedEnergy S q w c a b z') ∧
      (∀ y', dualEnergy S q w c a b y ≤ dualEnergy S q w c a b y') := by
  let z := (D S q w c b - D S q w c a) / (exp b - exp a)
  let y := exp a * z - D S q w c a
  change weightedEnergy S q w c a b z = dualEnergy S q w c a b y ∧
      (∀ z', weightedEnergy S q w c a b z ≤ weightedEnergy S q w c a b z') ∧
      (∀ y', dualEnergy S q w c a b y ≤ dualEnergy S q w c a b y')
  have hden := sub_pos.mpr (exp_lt_exp.mpr hab)
  have hza : D S q w c a - exp a * z + y = 0 := by dsimp [y]; ring
  have hzb : D S q w c b - exp b * z + y = 0 := by
    have h := div_mul_cancel₀ (D S q w c b - D S q w c a) hden.ne'
    change z * (exp b - exp a) = _ at h
    dsimp [y]
    linarith [show z * (exp b - exp a) = z * exp b-z * exp a by ring]
  have hE := boundary_identity S q w c hab.le z y
  rw [hza, hzb] at hE
  have heq : weightedEnergy S q w c a b z = dualEnergy S q w c a b y := by
    apply sub_eq_zero.mp
    simpa using hE
  refine ⟨heq, ?_, ?_⟩
  · intro z'
    rw [heq]
    apply sub_nonneg.mp
    rw [boundary_identity S q w c hab.le z' y]
    have haShift : D S q w c a - exp a * z' + y = exp a * (z-z') := by linarith
    have hbShift : D S q w c b - exp b * z' + y = exp b * (z-z') := by linarith
    have hscale (t u : ℝ) : exp (-t) * (exp t * u)^2 = exp t * u^2 := by
      rw [exp_neg]
      field_simp
    rw [haShift, hbShift, hscale, hscale, ← sub_mul]
    exact mul_nonneg hden.le (sq_nonneg _)
  · intro y'
    rw [← heq]
    apply sub_nonpos.mp
    rw [boundary_identity S q w c hab.le z y']
    have haShift : D S q w c a - exp a * z + y' = y'-y := by linarith
    have hbShift : D S q w c b - exp b * z + y' = y'-y := by linarith
    rw [haShift, hbShift, ← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (exp_le_exp.mpr (by linarith)))
      (sq_nonneg _)
end

end CylinderBand.Dual

#print axioms CylinderBand.Dual.pulse_right
#print axioms CylinderBand.Dual.D_eq
#print axioms CylinderBand.Dual.D_continuous
#print axioms CylinderBand.Dual.D_right
#print axioms CylinderBand.Dual.prefix_measurable
#print axioms CylinderBand.Dual.prefix_abs
#print axioms CylinderBand.Dual.product_integrable
#print axioms CylinderBand.Dual.centered_integrable
#print axioms CylinderBand.Dual.shifted_right
#print axioms CylinderBand.Dual.boundary_identity
#print axioms CylinderBand.Dual.weighted_le_dual
#print axioms CylinderBand.Dual.dual_le_weighted
#print axioms CylinderBand.Dual.weighted_first_moment
#print axioms CylinderBand.Dual.dual_first_moment
#print axioms CylinderBand.Dual.common_minimizers
