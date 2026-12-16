import LiuOpening

/-! Liu pp. 27–29. Three real readings in the order of the original
cylinder turns. The phase average uses the same normalization at zero. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Opening
open Between Triplet

theorem turns (a b c : ℤ) :
    fwd (paint a b c) = 36 * paint b c a ∧
    rev (paint a b c) = 36 * paint c a b := by
  rw [coordinates,coordinates,coordinates]
  unfold fwd rev
  rw [interaction_table.2.1,interaction_table.2.2.1,
    show (36 : Quaternion ℤ) = ⟨36,0,0,0⟩ by rfl]
  constructor <;> apply Quaternion.ext <;> simp <;> ring

abbrev Triple := ℝ × ℝ × ℝ
def phases (x y : ℝ) : Triple :=
  (2*x,-x-Real.sqrt 3*y,-x+Real.sqrt 3*y)
def turn (x y : ℝ) := ((-x-Real.sqrt 3*y)/2,(Real.sqrt 3*x-y)/2)
def shifted (d : ℝ) (v : Triple) := (2*d+v.1,2*d+v.2.1,2*d+v.2.2)
def avg (u v : Triple) := (u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2)/3

theorem phase_turn (x y : ℝ) :
    let z := phases x y
    phases (turn x y).1 (turn x y).2 = (z.2.1,z.2.2,z.1) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [phases,turn,Prod.mk.injEq]
  refine ⟨by ring,?_,?_⟩
  · linear_combination -x/2 * h
  · linear_combination x/2 * h

theorem averaged (d e x y u v : ℝ) :
    avg (shifted d (phases x y)) (shifted e (phases u v)) =
    4*d*e + 2*(x*u+y*v) := by
  unfold avg shifted phases
  dsimp
  linear_combination 2*y*v/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

/-- Liu's two phases 1 and i with both offsets retained. -/
def twoPhase (d e x y u v : ℝ) :=
  ((2*d+2*x)*(2*e+2*u) + (2*d-2*y)*(2*e-2*v))/2

theorem phase_difference (d e x y u v : ℝ) :
    twoPhase d e x y u v - avg (shifted d (phases x y)) (shifted e (phases u v)) =
    2*e*(x-y)+2*d*(u-v) := by
  rw [averaged]
  unfold twoPhase
  ring

/-- A nontrivial character and its translate both have zero sum.
Three turns perform the linear cancellation separately at each slot. -/
theorem same_sum {ι : Type} (s : Finset ι) (d e : ℝ) (x y u v : ι → ℝ)
    (hx : ∑ i ∈ s, x i = 0) (hy : ∑ i ∈ s, y i = 0)
    (hu : ∑ i ∈ s, u i = 0) (hv : ∑ i ∈ s, v i = 0) :
    ∑ i ∈ s, twoPhase d e (x i) (y i) (u i) (v i) =
    ∑ i ∈ s, avg (shifted d (phases (x i) (y i))) (shifted e (phases (u i) (v i))) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp only [phase_difference, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hx, hy, hu, hv]
  ring

theorem read_phases (d x y : ℝ) :
    let a := shifted d (phases x y)
    (a.1+a.2.1+a.2.2, 2*a.1-a.2.1-a.2.2, Real.sqrt 3*(a.2.2-a.2.1)) =
    (6*d,6*x,6*y) := by
  simp only [shifted,phases,Prod.mk.injEq]
  exact ⟨by ring,by ring,by linear_combination 2*y * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)⟩

theorem nonnegative (d x y : ℝ) (hd : 0 ≤ d) (h : x^2+y^2 ≤ d^2) :
    let a := shifted d (phases x y)
    0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have bound (u : ℝ) (hu : u^2 ≤ 4*d^2) : 0 ≤ 2*d+u := by
    by_contra! hn
    nlinarith
  simp only [shifted,phases]
  refine ⟨bound _ (by nlinarith [sq_nonneg y]),bound _ ?_,bound _ ?_⟩
  · have h' : (-x-Real.sqrt 3*y)^2 + (Real.sqrt 3*x-y)^2 = 4*(x^2+y^2) := by
      linear_combination (x^2+y^2)*hs
    nlinarith [sq_nonneg (Real.sqrt 3*x-y)]
  · have h' : (-x+Real.sqrt 3*y)^2 + (Real.sqrt 3*x+y)^2 = 4*(x^2+y^2) := by
      linear_combination (x^2+y^2)*hs
    nlinarith [sq_nonneg (Real.sqrt 3*x+y)]
end PrimeHorn.InnerPaint.Opening
end
open PrimeHorn.InnerPaint.Opening
#print axioms turns
#print axioms phase_turn
#print axioms averaged
#print axioms phase_difference
#print axioms same_sum
#print axioms read_phases
#print axioms nonnegative
