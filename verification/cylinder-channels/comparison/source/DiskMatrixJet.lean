import ContourTaylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Data.Matrix.Mul

/-!
# Triangular multiplication for the Taylor coefficients at one point

The only function data in the first m rows are derivatives of orders below m.
We use factorial-normalized derivatives throughout.
-/

namespace FieldTarget.DiskMatrix

open Metric Finset Complex
open scoped NNReal Topology

noncomputable section

def jet (F : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ := iteratedDeriv n F c / n.factorial

def row (a b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n+1), b i * a (n-i)

def lower (a : ℕ → ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun j i => if i ≤ j then a (j.val - i.val) else 0

theorem mulVec_eq (a b : ℕ → ℂ) {m : ℕ} (j : Fin m) :
    (lower a m).mulVec (fun i => b i.val) j = row a b j.val := by
  change ∑ i : Fin m, (if i ≤ j then a (j.val - i.val) else 0) * b i.val = _
  let f := fun i : ℕ => if i ≤ j.val then b i * a (j.val - i) else 0
  calc
    _ = ∑ i : Fin m, f i.val := by
      apply sum_congr rfl
      intro i _
      simp only [f, Fin.le_def]
      split <;> simp [mul_comm]
    _ = ∑ i ∈ range m, f i := Fin.sum_univ_eq_sum_range f m
    _ = ∑ i ∈ range (j.val + 1), f i := by
      symm
      apply sum_subset (range_mono j.isLt)
      intro i _ hi
      simp only [mem_range, Nat.lt_succ_iff] at hi
      exact ite_eq_right hi
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))

theorem contour_jet {F : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (closedBall c R)) (n : ℕ) :
    contourTaylorCoeff F c R n = jet F c n := by
  have ha := hF.analyticAt (closedBall_mem_nhds c hR)
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hp := (hF.hasFPowerSeriesOnBall (R := r) (show 0 < r from hR)).hasFPowerSeriesAt
  have he := hp.eq_formalMultilinearSeries ha.hasFPowerSeriesAt
  change (cauchyPowerSeries F c (r : ℝ) n) (fun _ => 1) = _
  rw [he, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
  rfl

theorem jet_deriv (F : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    iteratedDeriv n F c = (n.factorial : ℂ) * jet F c n := by
  rw [jet, mul_div_cancel₀ _ (show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)]

theorem jet_mul {F W : ℂ → ℂ} {c : ℂ} (hW : AnalyticAt ℂ W c) (hF : AnalyticAt ℂ F c)
    (n : ℕ) : jet (W * F) c n = row (jet F c) (jet W c) n := by
  rw [jet, div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero n),
    iteratedDeriv_mul hW.contDiffAt hF.contDiffAt, row, sum_mul]
  apply sum_congr rfl
  intro i hi
  have h : (n.choose i:ℂ) * (i.factorial:ℂ) * ((n-i).factorial:ℂ) = (n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [jet_deriv W, jet_deriv F, ← h]
  ring

def defect (W F : ℂ → ℂ) : ℂ → ℂ := W * F - (fun _ => 1)

theorem defect_jet {F W : ℂ → ℂ} {c : ℂ} (hW : AnalyticAt ℂ W c) (hF : AnalyticAt ℂ F c)
    (n : ℕ) : jet (defect W F) c n =
      row (jet F c) (jet W c) n - (if n = 0 then 1 else 0) := by
  rw [← jet_mul hW hF, defect, jet, iteratedDeriv_sub (hW.mul hF).contDiffAt
    (contDiffAt_const), iteratedDeriv_const, sub_div, jet]
  by_cases h : n = 0
  · simp [h]
  · simp [h]

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.mulVec_eq
#print axioms FieldTarget.DiskMatrix.contour_jet
#print axioms FieldTarget.DiskMatrix.jet_deriv
#print axioms FieldTarget.DiskMatrix.jet_mul
#print axioms FieldTarget.DiskMatrix.defect_jet
