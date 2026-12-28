import RayAbel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! A finite Abel identity for Lipschitz tests, including both endpoint atoms
with the strict-prefix convention of RayAbel. -/
noncomputable section
namespace PrimeOrb.LipschitzTest
open Filter Real Finset MeasureTheory NumberField
open OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {W : ℝ → ℝ} {x y : ℝ} (lip : LipschitzWith 1 W)
include lip

lemma ac (a b : ℝ) : AbsolutelyContinuousOnInterval W a b :=
  lip.lipschitzOnWith.absolutelyContinuousOnInterval

lemma integrable (w : Weight) (p : OrbArithmetic.Sharp.Prime) :
    IntervalIntegrable (gate w (deriv W) p) volume x y := by
  have i : IntervalIntegrable ((Set.Iic (loc p)).indicator (deriv W)) volume x y :=
    intervalIntegrable_iff.mpr
      ((ac lip x y).intervalIntegrable_deriv.def'.indicator measurableSet_Iic)
  exact i.const_mul (w p)

lemma eval (w : Weight) (p : OrbArithmetic.Sharp.Prime) (hp : p ∈ lower y \ lower x) :
    (∫ u in x..y, gate w (deriv W) p u) = w p*(W (loc p)-W x) := by
  rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
  unfold gate
  rw [intervalIntegral.integral_const_mul,show Set.Iic (loc p) = {u | u ≤ loc p} by rfl,
    intervalIntegral.integral_indicator ⟨hp.2,hp.1.le⟩,(ac lip x (loc p)).integral_deriv_eq_sub]

variable (xy : x ≤ y)
include xy

lemma sums (w : Weight) :
    IntervalIntegrable (fun u => (cut w y-cut w u)*deriv W u) volume x y := by
  refine (int_sum (S := lower y \ lower x) (f := gate w (deriv W))
    (fun p _ => integrable lip w p)).congr ?_
  intro u hu
  rw [Set.uIoc_of_le xy] at hu
  exact gate_sum w (deriv W) hu.1.le hu.2

lemma primes (w : Weight) :
    (∫ u in x..y, (cut w y-cut w u)*deriv W u) =
    cut (reweighted w W) y - cut (reweighted w W) x - (cut w y-cut w x)*W x := by
  have eq : (∫ u in x..y, (cut w y-cut w u)*deriv W u) =
      ∫ u in x..y, ∑ p ∈ lower y \ lower x, gate w (deriv W) p u := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le xy] at hu
    exact (gate_sum w (deriv W) hu.1 hu.2).symm
  have le : lower x ⊆ lower y := fun p h => mem_lower.mpr ((mem_lower.mp h).trans_le xy)
  rw [eq,intervalIntegral.integral_finsetSum (f := gate w (deriv W))
      (fun p _ => integrable lip w p)]
  unfold cut
  rw [← sum_sdiff_eq_sub le,← sum_sdiff_eq_sub le,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun p hp => by rw [eval lip w p hp,reweighted,mul_sub]

omit xy in
lemma main :
    (∫ u in x..y, (y-u)*deriv W u) = (∫ u in x..y, W u) - (y-x)*W x := by
  have smooth : ContDiff ℝ 1 (fun u : ℝ => y-u) := contDiff_const.sub contDiff_id
  have h : AbsolutelyContinuousOnInterval (fun u : ℝ => y-u) x y :=
    smooth.contDiffOn.absolutelyContinuousOnInterval
  have der : deriv (fun u : ℝ => y-u) = (fun _ => (-1:ℝ)) := by
    funext u
    simp
  have e := h.integral_mul_deriv_eq_deriv_mul (ac lip x y)
  rw [der] at e
  simp only [sub_self,zero_mul,neg_one_mul,intervalIntegral.integral_neg] at e
  linarith only [e]

theorem abel (w : Weight) (d : ℝ) :
    cut (reweighted w W) y - cut (reweighted w W) x - (∫ u in x..y, W u)/d =
      (cut w y - cut w x - (y-x)/d)*W x +
      ∫ u in x..y, (cut w y - cut w u - (y-u)/d)*deriv W u := by
  have e : IntervalIntegrable (fun u => (y-u)*deriv W u) volume x y :=
    (ac lip x y).intervalIntegrable_deriv.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have a : (∫ u in x..y, (cut w y - cut w u - (y-u)/d)*deriv W u) =
      (∫ u in x..y, (cut w y-cut w u)*deriv W u) - (∫ u in x..y, (y-u)*deriv W u)/d := by
    rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub (sums lip xy w)
      (e.div_const d)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  rw [a,primes lip xy w,main lip]
  ring

theorem error (w : Weight) (d E : ℝ)
    (atx : |W x| ≤ 1) (h : ∀ u ∈ Set.Icc x y, |cut w y - cut w u - (y-u)/d| ≤ E) :
    |cut (reweighted w W) y - cut (reweighted w W) x - (∫ u in x..y, W u)/d| ≤
      E * (1 + (y-x)) := by
  rw [abel lip xy,mul_add E,mul_one]
  apply (abs_add_le ..).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) atx).trans (h x ⟨le_rfl,xy⟩)
  · rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr xy)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le xy] at hu
    rw [norm_mul]
    have hv : ‖deriv W u‖ ≤ 1 := by simpa using (norm_deriv_le_of_lipschitz (x₀ := u) lip)
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
      (by rw [Real.norm_eq_abs]; exact h u ⟨hu.1.le,hu.2⟩)

#print axioms abel
#print axioms error
end PrimeOrb.LipschitzTest
