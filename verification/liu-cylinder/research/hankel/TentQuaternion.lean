import TentAverage
import QuaternionFit

/-!
Four coordinates integrate Liu's weight exactly on either side
of the evaluation point. A transition inside a cell costs a cubic
factor, independently of the signed reading on that cell.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell.Moment
open MeasureTheory

def weight (z : ℝ) := z^2 * Smooth.density z

def paint (v g : ℝ) : Quaternion ℝ := ⟨g,v^2*g,v^3*g,v^4*g⟩

def project (d : ℝ) (q : Quaternion ℝ) : ℝ :=
  6*d^2*q.imI - 8*d^3*q.imJ + 3*d^4*q.imK

theorem left {d v : ℝ} (g : ℝ) (h : 1 ≤ d*v) :
    weight (d*v) * g = (paint v g).re := by
  have hn : d*v ≠ 0 := (zero_lt_one.trans_le h).ne'
  change weight (d*v) * g = g
  unfold weight Smooth.density
  split
  · rename_i hy
    rw [le_antisymm hy h]
    ring
  · rw [mul_one_div, div_self (pow_ne_zero _ hn), one_mul]

theorem right {d v : ℝ} (g : ℝ) (h : d*v ≤ 1) :
    weight (d*v) * g = project d (paint v g) := by
  simp only [weight, Smooth.density, ite_eq_left h, project, paint]
  ring

theorem join {z : ℝ} (hz : z ≤ 1) :
    1 - weight z = (1-z)^3 * (1+3*z) := by
  simp only [weight, Smooth.density, ite_eq_left hz]
  ring

theorem near_join {z h : ℝ} (hz : 0 < z) (hh : 0 ≤ h) (he : 1-z ≤ h) :
    |1-weight z| ≤ 4*h^3 := by
  rcases le_total z 1 with h1|h1
  · have hn : 0 ≤ 1-z := by linarith
    rw [join h1, abs_of_nonneg (by positivity)]
    calc
      _ ≤ h^3 * 4 := mul_le_mul (pow_le_pow_left₀ (by linarith) he 3)
        (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  · have hw : weight z = 1 := by
      simpa [paint] using left (d := 1) (v := z) 1 (by simpa using h1)
    rw [hw, sub_self, abs_zero]
    positivity

def integral (a b : ℝ) (v g : ℝ → ℝ) : Quaternion ℝ :=
  ⟨∫ t in a..b, g t,
   ∫ t in a..b, (v t)^2 * g t,
   ∫ t in a..b, (v t)^3 * g t,
   ∫ t in a..b, (v t)^4 * g t⟩

theorem after {a b d : ℝ} {v g : ℝ → ℝ} (hv : Continuous v) (hg : Continuous g)
    (h : ∀ t ∈ Set.uIcc a b, d * v t ≤ 1) :
    (∫ t in a..b, weight (d * v t) * g t) = project d (integral a b v g) := by
  have ci (k : ℝ) (n : ℕ) : Continuous (fun t => k * (v t ^ n * g t)) := by fun_prop
  calc
    _ = ∫ t in a..b, project d (paint (v t) (g t)) :=
      intervalIntegral.integral_congr (fun t ht => right _ (h t ht))
    _ = _ := by
      simp only [project, paint, integral]
      have h2 := ci (6*d^2) 2
      have h3 := ci (8*d^3) 3
      have h4 := ci (3*d^4) 4
      rw [intervalIntegral.integral_add
        (f := fun t => 6*d^2*(v t^2*g t) - 8*d^3*(v t^3*g t))
        ((h2.sub h3).intervalIntegrable a b) (h4.intervalIntegrable a b),
        intervalIntegral.integral_sub (h2.intervalIntegrable a b) (h3.intervalIntegrable a b)]
      simp only [intervalIntegral.integral_const_mul]

theorem before {a b d : ℝ} {v g : ℝ → ℝ}
    (h : ∀ t ∈ Set.uIcc a b, 1 ≤ d * v t) :
    (∫ t in a..b, weight (d * v t) * g t) = (integral a b v g).re := by
  exact intervalIntegral.integral_congr (fun t ht => left _ (h t ht))

theorem across {a b d h B : ℝ} {v g : ℝ → ℝ} (hv : Continuous v) (hg : Continuous g)
    (hh : 0 ≤ h) (hz : ∀ t ∈ Set.uIcc a b, 0 < d*v t)
    (he : ∀ t ∈ Set.uIcc a b, 1-d*v t ≤ h)
    (hb : ∀ t ∈ Set.uIcc a b, |g t| ≤ B) :
    |(integral a b v g).re - (∫ t in a..b, weight (d*v t)*g t)| ≤ 4*h^3*B*|b-a| := by
  have hc : Continuous weight := (continuous_id.pow 2).mul Smooth.cont_density
  have hw : Continuous (fun t => weight (d*v t)*g t) := by fun_prop
  change |(∫ t in a..b, g t) - _| ≤ _
  rw [← intervalIntegral.integral_sub (hg.intervalIntegrable a b) (hw.intervalIntegrable a b),
    ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hm := Set.uIoc_subset_uIcc ht
  rw [Real.norm_eq_abs, ← one_sub_mul, abs_mul]
  exact mul_le_mul (near_join (hz t hm) hh (he t hm)) (hb t hm)
    (abs_nonneg _) (by positivity)

#print axioms left
#print axioms right
#print axioms join
#print axioms near_join
#print axioms after
#print axioms before
#print axioms across
end FieldTarget.CylinderThesis.TurnPulse.Cell.Moment
