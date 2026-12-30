import PaintBlockFit

/-! Square-root coordinates retain the absolute and signed mass of a finite wave. -/
noncomputable section
namespace GreenSignFit
open FieldTarget.Spire.Block
open FieldTarget.Spire.Second (jet)

variable {ι : Type} (S : Finset ι) (h X : ι → ℝ)

def x (i : ι) := Real.sqrt |X i|
def y (i : ι) := if 0 ≤ X i then x X i else -x X i
def V := ∑ i ∈ S, h i * |X i|
def D := ∑ i ∈ S, h i * X i

theorem x_sq (i : ι) : x X i ^ 2 = |X i| := Real.sq_sqrt (abs_nonneg _)

theorem y_abs (i : ι) : |y X i| = x X i := by
  have hx : 0 ≤ x X i := Real.sqrt_nonneg _
  unfold y
  split <;> simp [abs_of_nonneg hx]

theorem y_sq (i : ι) : y X i ^ 2 = |X i| := by
  rw [← sq_abs, y_abs, x_sq]

theorem x_mul_y (i : ι) : x X i * y X i = X i := by
  unfold y
  split
  · rename_i hi
    rw [← sq, x_sq, abs_of_nonneg hi]
  · rename_i hi
    rw [mul_neg, ← sq, x_sq, abs_of_nonpos (le_of_not_ge hi), neg_neg]

theorem xx_x : xx S h (x X) = V S h X := by simp only [xx, V, x_sq]
theorem xx_y : xx S h (y X) = V S h X := by simp only [xx, V, y_sq]
theorem xy_eq : xy S h (x X) (y X) = D S h X := by
  simp only [xy, D, mul_assoc, x_mul_y]

theorem integrate_eq (hh : ∀ i ∈ S, 0 ≤ h i) :
    integrate (fun i => Real.sqrt (h i) * x X i) (fun i => Real.sqrt (h i) * y X i)
      S.toList = jet 1 0 (ink (2 * V S h X) (V S h X) (D S h X)) := by
  rw [weighted S h (x X) (y X) hh]
  congr 2
  · rw [V, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [x_sq, y_sq]
    ring
  · simp only [V, y_abs, mul_assoc, ← sq, x_sq]
  · exact xy_eq S h X

theorem variance_eq :
    variance S h (x X) (y X) = V S h X - D S h X ^ 2 / V S h X := by
  rw [variance, xx_x, xx_y, xy_eq]

theorem mul_variance (hh : ∀ i ∈ S, 0 ≤ h i) :
    V S h X * variance S h (x X) (y X) = V S h X ^ 2 - D S h X ^ 2 := by
  rw [variance_eq]
  by_cases hv : V S h X = 0
  · have hb : |D S h X| ≤ V S h X := by
      unfold D V
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hh i hi)]
    have hd := abs_eq_zero.mp (le_antisymm (hb.trans_eq hv) (abs_nonneg _))
    simp [hv, hd]
  · rw [mul_sub, mul_div_cancel₀ _ hv, sq (V S h X)]

#print axioms x_sq
#print axioms y_abs
#print axioms y_sq
#print axioms x_mul_y
#print axioms xx_x
#print axioms xx_y
#print axioms xy_eq
#print axioms integrate_eq
#print axioms variance_eq
#print axioms mul_variance
end GreenSignFit
