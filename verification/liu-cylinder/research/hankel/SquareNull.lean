import SquareDiagonalMinor

/-! A sign test only on vectors where the first reading vanishes.
Compare any negative direction with any positive direction in the same
dimension by looking at the two places where their line meets zero. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset

def NullTest (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), Q (9/4) b N p 0 = 0 → Q (9/4) b N p 2 ≤ 0

theorem positive_root {a c : ℝ} (ha : a < 0) (hc : 0 < c) (b : ℝ) :
    ∃ x : ℝ, 0 < x ∧ a + b*x + c*x^2 = 0 := by
  have h := mul_neg_of_neg_of_pos ha hc
  have hs := Real.sq_sqrt (by nlinarith only [sq_nonneg b,h] : 0 ≤ b^2-4*a*c)
  have hu : b < Real.sqrt (b^2-4*a*c) := by
    nlinarith only [hs,h,Real.sqrt_nonneg (b^2-4*a*c)]
  refine ⟨(Real.sqrt (b^2-4*a*c)-b)/(2*c),div_pos (sub_pos.mpr hu) (by positivity),?_⟩
  generalize Real.sqrt (b^2-4*a*c) = u at *
  field_simp
  linear_combination hs

theorem line_order {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    {b A B C : ℝ} (h : ∀ x : ℝ, a + b*x + c*x^2 = 0 → A + B*x + C*x^2 ≤ 0) :
    c*A ≤ a*C := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, a + b*r + c*r^2 = 0 ∧ 0 ≤ (c*B-C*b)*r := by
    rcases le_total 0 (c*B-C*b) with hz|hz
    · obtain ⟨x,hx,hx'⟩ := positive_root ha hc b
      exact ⟨x,hx',mul_nonneg hz hx.le⟩
    · obtain ⟨x,hx,hx'⟩ := positive_root ha hc (-b)
      exact ⟨-x,by linarith only [hx'],mul_nonneg_of_nonpos_of_nonpos hz (by linarith)⟩
  have hh := mul_nonpos_of_nonneg_of_nonpos hc.le (h r hr)
  linarith only [he,hh,congrArg (fun t : ℝ => C*t) hr]

def polar (b : ℕ → ℂ) (N : ℕ) (p r : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, (p i*r j+r i*p j) *
    ((b (m+i+j)).re - 9/4 * (b (m+i+j+1)).re)

theorem blend (b : ℕ → ℂ) (N : ℕ) (p r : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    Q (9/4) b N (p + x • r) m =
      Q (9/4) b N p m + polar b N p r m * x + Q (9/4) b N r m * x^2 := by
  simp only [Q_real,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem compare_signs {b : ℕ → ℂ} (h : NullTest b) {N : ℕ} {p r : ℕ → ℝ}
    (hp : Q (9/4) b N p 0 < 0) (hr : 0 < Q (9/4) b N r 0) :
    Q (9/4) b N r 0 * Q (9/4) b N p 2 ≤ Q (9/4) b N p 0 * Q (9/4) b N r 2 := by
  apply line_order hp hr (b:=polar b N p r 0) (B:=polar b N p r 2)
  intro x hx
  rw [← blend] at hx
  rw [← blend]
  exact h _ _ hx

def keep (N : ℕ) (p : ℕ → ℝ) (i : ℕ) := if i < N then p i else 0

theorem extend (b : ℕ → ℂ) {N M : ℕ} (hn : N ≤ M) (p : ℕ → ℝ) (m : ℕ) :
    Q (9/4) b M (keep N p) m = Q (9/4) b N p m := by
  have hs : range N ⊆ range M := range_mono hn
  rw [Q_real,Q_real]
  trans ∑ i ∈ range N, ∑ j ∈ range M, keep N p i * keep N p j *
    ((b (m+i+j)).re - 9/4 * (b (m+i+j+1)).re)
  · exact (sum_subset hs fun i _ hi => by simp [keep,show ¬ i < N by simpa using hi]).symm
  refine sum_congr rfl fun i hi => ?_
  rw [show keep N p i = p i by simp [keep,mem_range.mp hi]]
  trans ∑ j ∈ range N, p i * keep N p j * ((b (m+i+j)).re - 9/4 * (b (m+i+j+1)).re)
  · exact (sum_subset hs fun j _ hj => by simp [keep,show ¬ j < N by simpa using hj]).symm
  exact sum_congr rfl fun j hj => by simp [keep,mem_range.mp hj]

end FieldTarget.NewtonReview.SquareTest
open FieldTarget.NewtonReview.SquareTest
#print axioms line_order
#print axioms compare_signs
#print axioms FieldTarget.NewtonReview.SquareTest.extend
