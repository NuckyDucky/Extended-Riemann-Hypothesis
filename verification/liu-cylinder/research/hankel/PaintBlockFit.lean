import PaintBlock
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
A sign-blind least-squares test. A different slope can be fitted on each
block. Both the area obstruction and the exact minimum are finite lemmas.
-/
noncomputable section
namespace FieldTarget.Spire.Block
open Second Finset
open FieldTarget.CylinderThesis.Triad (s ss s_pos)

variable {ι : Type}
def posArea (S : Finset ι) (w y : ι → ℝ) :=
  ∑ i ∈ S, w i * max 0 (y i)
def negArea (S : Finset ι) (w y : ι → ℝ) :=
  ∑ i ∈ S, w i * max 0 (-y i)
def lesser (S : Finset ι) (w y : ι → ℝ) :=
  min (posArea S w y) (negArea S w y)

theorem weighted (S : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    integrate (fun i => √(w i) * x i) (fun i => √(w i) * y i) S.toList =
    jet 1 0 (ink (∑ i ∈ S, w i*(x i^2+y i^2))
      (∑ i ∈ S, w i*x i*|y i|) (∑ i ∈ S, w i*x i*y i)) := by
  rw [fin]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (hw i hi),mul_add]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    linear_combination (x i*|y i|)*Real.sq_sqrt (hw i hi)
  · refine Finset.sum_congr rfl fun i hi => ?_
    linear_combination (x i*y i)*Real.sq_sqrt (hw i hi)

theorem painted_areas (S : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    integrate (fun i => √(w i)) (fun i => √(w i) * y i) S.toList =
    jet 1 0 (ink (∑ i ∈ S, w i*(1+y i^2))
      (posArea S w y + negArea S w y) (posArea S w y - negArea S w y)) := by
  have h := weighted S w (fun _ => 1) y hw
  simp only [mul_one,one_pow] at h
  rw [h,posArea,negArea,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (y i) with hy | hy
    · simp [abs_of_nonneg hy, max_eq_right hy, max_eq_left (neg_nonpos.mpr hy)]
    · simp [abs_of_nonpos hy, max_eq_left hy, max_eq_right (neg_nonneg.mpr hy)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (y i) with hy | hy
    · simp [max_eq_right hy, max_eq_left (neg_nonpos.mpr hy)]
    · simp [max_eq_left hy, max_eq_right (neg_nonneg.mpr hy)]

theorem extract (E P N : ℝ) :
    let z := ink E (P+N) (P-N)
    (-z.imJ - |z.imK / s|) / 2 = min P N := by
  dsimp only
  rw [(read _ _ _).2.1,(read _ _ _).2.2]
  rcases le_total P N with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring

def err (x y : ι → ℝ) (c : ℝ) (i : ι) := y i - c*x i
def loss (S : Finset ι) (w x y : ι → ℝ) (c : ℝ) :=
  ∑ i ∈ S, w i * (err x y c i)^2

/-- Neither sign can be erased by changing the slope without paying for the other. -/
theorem fit_floor (S : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 ≤ x i) (c b : ℝ) :
    lesser S w (err x y c) ^ 2 ≤ (∑ i ∈ S, w i) * loss S w x y b := by
  have hn : 0 ≤ lesser S w (err x y c) := by
    apply le_min <;> exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (le_max_left _ _)
  have hh : lesser S w (err x y c) ≤ ∑ i ∈ S, w i * |err x y b i| := by
    rcases le_total b c with h|h
    · apply (min_le_left _ _).trans
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      apply max_le (abs_nonneg _)
      apply le_trans _ (le_abs_self _)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (hx i hi)) _
    · apply (min_le_right _ _).trans
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      apply max_le (abs_nonneg _)
      apply le_trans _ (neg_le_abs _)
      exact neg_le_neg (sub_le_sub_left (mul_le_mul_of_nonneg_right h (hx i hi)) _)
  refine (pow_le_pow_left₀ hn hh 2).trans ?_
  unfold loss
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i hi
  rw [mul_pow,sq_abs,pow_two (w i),mul_assoc]

def xx (S : Finset ι) (w x : ι → ℝ) := ∑ i ∈ S, w i*(x i)^2
def xy (S : Finset ι) (w x y : ι → ℝ) := ∑ i ∈ S, w i*x i*y i
def best (S : Finset ι) (w x y : ι → ℝ) := xy S w x y / xx S w x
def variance (S : Finset ι) (w x y : ι → ℝ) :=
  xx S w y - xy S w x y ^ 2 / xx S w x

theorem completing_square (S : Finset ι) (w x y : ι → ℝ)
    (hp : 0 < xx S w x) (b : ℝ) :
    loss S w x y b = variance S w x y + xx S w x * (b - best S w x y)^2 := by
  have hh : loss S w x y b = xx S w y - 2*b*xy S w x y + b^2*xx S w x := by
    unfold loss xx xy err
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh,variance,best]
  field_simp
  ring

theorem floor_variance (S : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hp : 0 < xx S w x) (c : ℝ) :
    lesser S w (err x y c) ^ 2 ≤ (∑ i ∈ S, w i) * variance S w x y := by
  simpa only [completing_square S w x y hp, sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] using fit_floor S w x y hw hx c (best S w x y)

theorem raw_projection (S : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ z : H, integrate (fun i => √(w i) * x i) (fun i => √(w i) * y i) S.toList =
    jet 1 0 z ∧ z.re - xx S w x - (z.imK/s)^2 / xx S w x = variance S w x y := by
  rw [weighted S w x y hw]
  refine ⟨_,rfl,?_⟩
  rw [(read _ _ _).1,(read _ _ _).2.2]
  unfold variance xx xy
  simp only [mul_add,Finset.sum_add_distrib]
  ring

#print axioms painted_areas
#print axioms extract
#print axioms fit_floor
#print axioms completing_square
#print axioms floor_variance
#print axioms raw_projection
end FieldTarget.Spire.Block
