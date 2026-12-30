import RayAbel

/-! ## A common error bound for the two weights -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points

structure Calibrated (W V : ℝ → ℝ) (M L : ℕ) : Prop extends SmoothWeight W V where
  slope : ∀ u : ℝ, 1/2 ≤ u → |V u| ≤ |W u|
  size : ∀ u : ℝ, 1/2 ≤ u → |W u| * loss M u ≤ floorScale u * u^L

variable {W V : ℝ → ℝ} {M L : ℕ} {x y B : ℝ}
variable {K : Type} [Field K] [NumberField K]

lemma int_floor (x y : ℝ) :
    (∫ u in x..y, floorScale u) = 2*(floorScale y-floorScale x) := by
  unfold floorScale
  rw [intervalIntegral.integral_comp_div exp (by norm_num : (2:ℝ) ≠ 0),
    integral_exp,smul_eq_mul]

lemma abs_bound (T : ℝ → ℝ) (B : ℝ) (xy : x ≤ y)
    (le : ∀ u ∈ Set.Icc x y, |T u| ≤ B*floorScale u) :
    |∫ u in x..y, T u| ≤ B * (2*(floorScale y-floorScale x)) := by
  have c : Continuous floorScale := by unfold floorScale;fun_prop
  have i := (c.intervalIntegrable x y (μ := volume)).const_mul B
  have e := intervalIntegral.norm_integral_le_of_norm_le (f := T) xy
    (Eventually.of_forall (fun u hu => by rw [Real.norm_eq_abs]; exact le u ⟨hu.1.le,hu.2⟩)) i
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,int_floor] at e
  exact e

namespace Calibrated

variable (q : Calibrated W V M L) (cap : ∀ t ≥ (1:ℝ)/2, intervalsAt K M B t)
    (hb : 1 ≤ B) (hx : 1/2 ≤ x) (xy : x ≤ y) (g : Gal(K/ℚ))

include q cap hb hx xy
omit xy in
lemma test_cost {u A : ℝ} (hu : u ∈ Set.Icc x y) (ha : |A| ≤ |W u|) :
    |(cut (ordinary g) y - cut (ordinary g) u - (y-u)/Module.finrank ℚ K) * A| ≤
      (B*y^L)*floorScale u := by
  have l := hx.trans hu.1
  have up : 0 < u := by linarith only [l]
  have b := zero_le_one.trans hb
  have t := (loss_pos M up).le
  have h := cap u l y hu.2 g
  rw [abs_mul]
  calc
    _ ≤ (B*loss M u)*|A| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ ≤ (B*loss M u)*|W u| := mul_le_mul_of_nonneg_left ha (mul_nonneg b t)
    _ = B*(|W u| * loss M u) := by ring
    _ ≤ B*(floorScale u*y^L) := mul_le_mul_of_nonneg_left ((q.size u l).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le hu.2 _) (scale_pos _).le)) b
    _ = _ := by ring

theorem partial_bound :
    |cut (reweighted (ordinary g) W) y - cut (reweighted (ordinary g) W) x -
      (∫ u in x..y, W u)/Module.finrank ℚ K| ≤ 2*B*floorScale y*y^L := by
  let D := fun u => cut (ordinary g) y - cut (ordinary g) u - (y-u)/Module.finrank ℚ K
  have b := q.test_cost cap hb hx g (u := x) ⟨le_rfl,xy⟩ le_rfl
  have e := abs_bound (fun u => D u * V u) (B*y^L) xy
    (fun u hu => q.test_cost cap hb hx g hu (q.slope _ (hx.trans hu.1)))
  have p := scale_pos x
  have y0 : 0 ≤ y := by linarith only [hx,xy]
  have a := zero_le_one.trans hb
  have low : 0 ≤ B*y^L*floorScale x := by positivity
  rw [q.toSmoothWeight.partial_sum hx xy]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add b e).trans (by linarith only [low])
end Calibrated

#print axioms int_floor
#print axioms abs_bound
#print axioms Calibrated.partial_bound
end OrbArithmetic.Sharp
