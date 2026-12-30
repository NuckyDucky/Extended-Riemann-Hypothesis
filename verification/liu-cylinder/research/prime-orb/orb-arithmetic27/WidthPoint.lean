import WidthNested

/-! ## From sustained excess to pointwise control at every direction -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



open MeasureTheory

open FieldTarget.AxisInterior
open OrbArithmetic.Varying
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P} {E : ℝ}

def shiftWidth (m : ℕ) := 1/(m:ℝ)^101

lemma log_shift (s : Scale q P) {z y p : ℝ} (hp : 0 < p)
    (small : exp z * p ≤ s.b) (hy : y ∈ Set.Icc (z-shiftWidth s.m) z) :
    |exp y*p - exp z*p| ≤ 1/(s.m:ℝ)^100 := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have lo : y-z ≥ -shiftWidth s.m := by linarith only [hy.1]
  have u : exp y*p = exp (y-z) * (exp z*p) := by
    rw [← mul_assoc,← exp_add,sub_add_cancel]
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr hy.2) hp.le)),neg_sub,u]
  have h := mul_le_mul_of_nonneg_right
    ((add_le_add_left lo 1).trans (add_one_le_exp (y-z))) (mul_pos (exp_pos z) hp).le
  calc
    _ ≤ shiftWidth s.m * (exp z*p) := by linarith only [h]
    _ ≤ shiftWidth s.m * s.m := mul_le_mul_of_nonneg_left
      (small.trans (by exact_mod_cast s.b_le_m)) (by unfold shiftWidth;positivity)
    _ = _ := by unfold shiftWidth; field_simp

/-- Give the existing b, m, H and L a different regular core. -/
def changeCore (s : Scale q P) (O : Band) (reg : RegularL s.b s.m q s.L O) : Scale q P :=
  {s with core := O, regL := reg}

lemma thick_spike (s : Scale q P) {I O : Band} (ri : RegularL s.b s.m q s.L I)
    (stable : ∀ x ∈ I.carrier, ∀ y : ℝ, |y-x| ≤ 1/(s.m:ℝ)^100 → y ∈ O.carrier)
    {z y : ℝ} (hy : y ∈ Set.Icc (z-shiftWidth s.m) z) (g : Gal(K/ℚ)) :
    I.weight (exp z) (primeWeight g) ≤ O.weight (exp y) (primeWeight g) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => primeWeight_nonneg g p)
  intro p hp
  have x := I.mem_primes.mp hp
  exact O.mem_primes.mpr (stable _ x _ (log_shift s (by exact_mod_cast p.property.pos)
    (ri.subset (ri.core_subset x)).2 hy))

/-- Outside the one exceptional set for the outer core, all inner weights
have a simultaneous *pointwise* bound. -/
theorem inner_point (s : Scale q P) {I O : Band} (ri : RegularL s.b s.m q s.L I)
    (ro : RegularL s.b s.m q s.L O)
    (stable : ∀ x ∈ I.carrier, ∀ y : ℝ, |y-x| ≤ 1/(s.m:ℝ)^100 → y ∈ O.carrier)
    {z : ℝ}
    (good : ∀ a b : ℝ, a < b → exp b ≤ s.b/s.X → z ∈ Set.Icc a b →
      dips K (changeCore s O ro) E a b) (hd : exp z ≤ s.b/s.X) (g : Gal(K/ℚ)) :
    I.weight (exp z) (primeWeight g) < log q/Module.finrank ℚ K +
      (threshold (Module.finrank ℚ K) E + 101 * log s.m)/s.m := by
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hp := zero_lt_one.trans_le hm
  have hw : 0 < shiftWidth s.m := by unfold shiftWidth;positivity
  have h1 : shiftWidth s.m ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (n:=101) hm) |>.trans (by norm_num)
  have hz := sub_lt_self z hw
  obtain ⟨y,hy,h⟩ := good _ _ hz hd ⟨hz.le,le_rfl⟩ g
  have eq : log (min (z-(z-shiftWidth s.m)) 1) = -(101 * log s.m) := by
    rw [sub_sub_cancel,min_eq_left h1,shiftWidth,one_div,log_inv,log_pow]
    norm_num
  rw [eq,sub_neg_eq_add] at h
  exact (thick_spike s ri stable hy g).trans_lt h

#print axioms log_shift
#print axioms thick_spike
#print axioms inner_point
end OrbArithmetic.Width.Intervals
