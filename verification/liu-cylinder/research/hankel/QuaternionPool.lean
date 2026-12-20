import QuaternionFit

/-!
Pool overlapping blocks without counting the common sample twice.
The k components at any anchor slope contain the exact improvement
obtained by fitting one new slope after the union.
-/
noncomputable section
namespace FieldTarget.Spire.Block
open Finset
open FieldTarget.CylinderThesis.Triad (s)
variable {ι : Type} [DecidableEq ι] (S T : Finset ι) (w x y : ι → ℝ)

theorem scan_union (hw : ∀ i, 0 ≤ w i) :
    scan (S ∪ T) w x y + scan (S ∩ T) w x y = scan S w x y + scan T w x y := by
  have hs (A : Finset ι) : scan A w x y =
      ink (∑ i ∈ A, w i*(x i^2+y i^2)) (∑ i ∈ A, w i*x i*|y i|) (∑ i ∈ A, w i*x i*y i) := by
    rw [scan,weighted A w x y (fun i _ => hw i), recover_ink]
  rw [hs,hs,hs,hs]
  apply Quaternion.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,
    Quaternion.imJ_add,Quaternion.imK_add,ink]
  · exact sum_union_inter
  · rw [← neg_add,← neg_add,sum_union_inter]
  · rw [← mul_add,← mul_add,sum_union_inter]

omit [DecidableEq ι] in
theorem refit (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < xx S w x) (b : ℝ) :
    variance S w x y =
      loss S w x y b - ((scan S w x (err x y b)).imK / s)^2 / xx S w x := by
  rw [completing_square _ _ _ _ hp,balance _ _ _ _ hw,best]
  field_simp
  ring

def commonK (b : ℝ) := ((scan S w x (err x y b)).imK +
    (scan T w x (err x y b)).imK - (scan (S ∩ T) w x (err x y b)).imK) / s

theorem exact_pool (hw : ∀ i, 0 ≤ w i) (hp : 0 < xx (S ∪ T) w x) (b : ℝ) :
    variance (S ∪ T) w x y =
      loss S w x y b + loss T w x y b - loss (S ∩ T) w x y b -
        (commonK S T w x y b)^2 / xx (S ∪ T) w x := by
  have hk := congrArg QuaternionAlgebra.imK (scan_union S T w x (err x y b) hw)
  simp only [Quaternion.imK_add] at hk
  rw [refit _ _ _ _ (fun i _ => hw i) hp b,commonK,← hk,add_sub_cancel_right,
    ← union_loss w x y S T b,add_sub_cancel_right]

theorem pooled_slope (hw : ∀ i, 0 ≤ w i) (hp : 0 < xx (S ∪ T) w x) (b : ℝ) :
    best (S ∪ T) w x y = b + commonK S T w x y b / xx (S ∪ T) w x := by
  have hk := congrArg QuaternionAlgebra.imK (scan_union S T w x (err x y b) hw)
  simp only [Quaternion.imK_add] at hk
  rw [commonK,← hk,add_sub_cancel_right,balance _ _ _ _ (fun i _ => hw i),best]
  field_simp
  ring

#print axioms scan_union
#print axioms refit
#print axioms exact_pool
#print axioms pooled_slope
end FieldTarget.Spire.Block
