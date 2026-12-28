import RayExtend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! ## An exact partial summation identity for both sharp endpoints -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

def reweighted (w : Weight) (W : ℝ → ℝ) (p : Prime) := w p * W (loc p)
def gate (w : Weight) (V : ℝ → ℝ) (p : Prime) (u : ℝ) :=
  w p * (Set.Iic (loc p)).indicator V u

structure SmoothWeight (W V : ℝ → ℝ) : Prop where
  der : ∀ x : ℝ, 1/2 ≤ x → HasDerivAt W (V x) x
  cont : ∀ x : ℝ, 1/2 ≤ x → ContinuousAt V x

variable {W V : ℝ → ℝ} {x y : ℝ}

lemma gate_sum (w : Weight) (V : ℝ → ℝ) {u : ℝ} (xu : x ≤ u) (uy : u ≤ y) :
    ∑ p ∈ lower y \ lower x, gate w V p u = (cut w y-cut w u) * V u := by
  have le : lower u ⊆ lower y := fun p h => mem_lower.mpr ((mem_lower.mp h).trans_le uy)
  have eq : (lower y \ lower x).filter (fun p => u ≤ loc p) = lower y \ lower u := by
    ext p
    simp only [mem_filter,Finset.mem_sdiff,mem_lower,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,xu.trans h.2⟩,h.2⟩⟩
  rw [cut,cut,← sum_sdiff_eq_sub le,← eq,sum_mul,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : u ≤ loc p
  · rw [gate,Set.indicator_of_mem (show u ∈ Set.Iic (loc p) from h),ite_eq_left h]
  · rw [gate,Set.indicator_of_notMem (show u ∉ Set.Iic (loc p) from h),ite_eq_right h,mul_zero]

namespace SmoothWeight
variable (s : SmoothWeight W V) (hx : (1:ℝ)/2 ≤ x) (xy : x ≤ y)
include s hx xy

lemma cont_on : ContinuousOn V (Set.uIcc x y) := by
  rw [Set.uIcc_of_le xy]
  exact fun u hu => (s.cont u (hx.trans hu.1)).continuousWithinAt

lemma derivative : ∀ u ∈ Set.uIcc x y, HasDerivAt W (V u) u := by
  rw [Set.uIcc_of_le xy]
  exact fun u hu => s.der u (hx.trans hu.1)

lemma gate_int (w : Weight) (p : Prime) : IntervalIntegrable (gate w V p) volume x y := by
  have i : IntervalIntegrable ((Set.Iic (loc p)).indicator V) volume x y :=
    intervalIntegrable_iff.mpr ((s.cont_on hx xy).intervalIntegrable.def'.indicator measurableSet_Iic)
  exact i.const_mul (w p)

omit xy in
lemma gate_eval (w : Weight) (p : Prime) (hp : p ∈ lower y \ lower x) :
    (∫ u in x..y, gate w V p u) = w p*(W (loc p)-W x) := by
  rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
  unfold gate
  rw [intervalIntegral.integral_const_mul,show Set.Iic (loc p) = {u | u ≤ loc p} by rfl,
    intervalIntegral.integral_indicator ⟨hp.2,hp.1.le⟩,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (s.derivative hx hp.2)
      (s.cont_on hx hp.2).intervalIntegrable]

lemma sum_integrable (w : Weight) :
    IntervalIntegrable (fun u => (cut w y-cut w u)*V u) volume x y := by
  refine (int_sum (S := lower y \ lower x) (f := gate w V)
    (fun p _ => s.gate_int hx xy w p)).congr ?_
  intro u hu
  rw [Set.uIoc_of_le xy] at hu
  exact gate_sum w V hu.1.le hu.2

lemma prime_part (w : Weight) :
    (∫ u in x..y, (cut w y-cut w u)*V u) =
    cut (reweighted w W) y - cut (reweighted w W) x - (cut w y-cut w x)*W x := by
  have eq : (∫ u in x..y, (cut w y-cut w u)*V u) =
      ∫ u in x..y, ∑ p ∈ lower y \ lower x, gate w V p u := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le xy] at hu
    exact (gate_sum w V hu.1 hu.2).symm
  have le : lower x ⊆ lower y := fun p h => mem_lower.mpr ((mem_lower.mp h).trans_le xy)
  rw [eq,intervalIntegral.integral_finsetSum (f := gate w V)
      (fun p _ => s.gate_int hx xy w p)]
  unfold cut
  rw [← sum_sdiff_eq_sub le,← sum_sdiff_eq_sub le,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun p hp => by rw [s.gate_eval hx w p hp,reweighted,mul_sub]

lemma main_part :
    (∫ u in x..y, (y-u)*V u) = (∫ u in x..y, W u) - (y-x)*W x := by
  have der (u : ℝ) (_ : u ∈ Set.uIcc x y) :
      HasDerivAt (fun v => y-v) (-1) u := by simpa using (hasDerivAt_id' u).const_sub y
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => (-1:ℝ))
    der (s.derivative hx xy) intervalIntegrable_const (s.cont_on hx xy).intervalIntegrable
  simp only [sub_self,zero_mul,neg_one_mul,intervalIntegral.integral_neg] at e
  linarith only [e]

lemma partial_sum (w : Weight) (d : ℝ) :
    cut (reweighted w W) y - cut (reweighted w W) x - (∫ u in x..y, W u)/d =
      (cut w y - cut w x - (y-x)/d)*W x +
      ∫ u in x..y, (cut w y - cut w u - (y-u)/d)*V u := by
  have e : IntervalIntegrable (fun u => (y-u)*V u) volume x y :=
    (((continuous_const.sub continuous_id).continuousOn).mul (s.cont_on hx xy)).intervalIntegrable
  have a : (∫ u in x..y, (cut w y - cut w u - (y-u)/d)*V u) =
      (∫ u in x..y, (cut w y-cut w u)*V u) - (∫ u in x..y, (y-u)*V u)/d := by
    rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub (s.sum_integrable hx xy w)
      (e.div_const d)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  rw [a,s.prime_part hx xy,s.main_part hx xy]
  ring

end SmoothWeight

#print axioms gate_sum
#print axioms SmoothWeight.prime_part
#print axioms SmoothWeight.main_part
#print axioms SmoothWeight.partial_sum
end OrbArithmetic.Sharp
