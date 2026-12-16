import LiuRingPairs

/-! Finite tests suggested by Liu, Theorem 40.3 and the shifted matrix
discussion on p. 228. The four coordinates below are the varying
multiplicities only. No analytic estimate or realization is assumed. -/
noncomputable section
namespace FieldTarget.RingPaint.Probes
open Finset
def minus : Fin 4 → ℝ := ![-7,-3,55,91]
def plus : Fin 4 → ℝ := ![105,13,7,11]

variable {ι : Type} [Fintype ι]
def painted (f : ι → ℝ) := ∏ i, sheet (f i) 0
def pairs (f : ι → ℝ) := (painted f).snd.snd

theorem blind : painted minus = sheet 136 7132 ∧ painted plus = sheet 136 7132 := by
  unfold painted
  rw [product_formula,product_formula]
  norm_num [Fin.sum_univ_succ,minus,plus]

variable [DecidableEq ι]
def tag (f : ι → ℝ) (j : ι) (i : ι) := f i + if i = j then 1 else 0

theorem recover (f : ι → ℝ) (j : ι) :
    (painted f).fst.snd - (pairs (tag f j) - pairs f)/2 = f j := by
  have ha : ∑ i, tag f j i = (∑ i, f i) + 1 := by
    simp [tag,Finset.sum_add_distrib]
  have hb : ∑ i, tag f j i ^ 2 = (∑ i, f i ^ 2) + (2*f j + 1) := by
    calc
      _ = ∑ i, (f i ^ 2 + if i = j then 2*f j + 1 else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases h : i = j <;> simp [tag,h] <;> ring
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold pairs painted
  simp only [product_formula,ha,hb]
  change (∑ i, f i) - (((∑ i, f i) + 1)^2 - ((∑ i, f i ^ 2) + (2*f j + 1)) -
    ((∑ i, f i)^2 - ∑ i, f i ^ 2))/2 = f j
  ring

theorem separation : pairs (tag minus 0) = 7418 ∧ pairs (tag plus 0) = 7194 := by
  have a := recover minus 0
  have b := recover plus 0
  unfold pairs at *
  rw [blind.1] at a
  rw [blind.2] at b
  change 136 - ((painted (tag minus 0)).snd.snd - 7132)/2 = (-7 : ℝ) at a
  change 136 - ((painted (tag plus 0)).snd.snd - 7132)/2 = (105 : ℝ) at b
  constructor <;> linarith

/-- One copy of each of the four varying U-block eigenvalues.
This is a reduced product, not the determinant of the full matrix. -/
def shifted (f : Fin 4 → ℝ) (t : ℝ) := ∏ i, (t + 80 * f i)
theorem two_shifts :
    shifted minus 240 = 0 ∧ shifted minus 560 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < shifted plus t := by
  refine ⟨?_,?_,?_⟩
  · norm_num [shifted,Fin.prod_univ_succ,minus]
  · norm_num [shifted,Fin.prod_univ_succ,minus]
  · intro t ht
    apply Finset.prod_pos
    intro i _
    fin_cases i <;> norm_num [plus] <;> linarith
end FieldTarget.RingPaint.Probes
end
#print axioms FieldTarget.RingPaint.Probes.blind
#print axioms FieldTarget.RingPaint.Probes.recover
#print axioms FieldTarget.RingPaint.Probes.separation
#print axioms FieldTarget.RingPaint.Probes.two_shifts
