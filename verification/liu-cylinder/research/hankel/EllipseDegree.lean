import EllipseTower
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
The order of vanishing is exact on occupied shells. The finite
differences use the actual counts at integer levels. The polynomial is
a device for evaluating those differences.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Polynomial

def shellWalk (ps : List ℕ) (n : ℤ) (k : ℕ) := reps A (level ps n k)
def inc (f : ℕ → ℤ) := fwdDiff 1 f

theorem cast_diff (f : ℤ → ℤ) (r k : ℕ) :
    inc^[r] (fun j => f (j:ℤ)) k = (fwdDiff 1)^[r] f (k:ℤ) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [inc,fwdDiff] at ih ⊢
    rw [ih,ih,Nat.cast_add,Nat.cast_one]

theorem scale_diff (a b : ℤ) (f : ℕ → ℤ) (r k : ℕ) :
    inc^[r+1] (fun j => a*f j+b) k = a * (inc^[r+1] f k) := by
  induction r generalizing k with
  | zero => simp [inc,fwdDiff];ring
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ f]
    change inc^[r+1] (fun j => a*f j+b) (k+1) - inc^[r+1] (fun j => a*f j+b) k =
       a * (inc^[r+1] f (k+1) - inc^[r+1] f k)
    rw [ih,ih,mul_sub]

def heightPoly (r : ℕ) : ℤ[X] := (C 3*X + C 1)^r

theorem top_diff (r k : ℕ) :
    inc^[r] (fun j : ℕ => (3*(j:ℤ)+1)^r) k = 3^r * (r.factorial:ℤ) := by
  have he : (fun j : ℕ => (3*(j:ℤ)+1)^r) =
      (fun j : ℕ => (heightPoly r).eval (j:ℤ)) := by funext j;simp [heightPoly]
  have hd : (heightPoly r).natDegree = r := by
    rw [heightPoly,natDegree_pow,natDegree_linear (by decide : (3:ℤ) ≠ 0),mul_one]
  have ht := (heightPoly r).fwdDiff_iter_degree_eq_factorial
  rw [hd,heightPoly,leadingCoeff_pow,leadingCoeff_linear (by decide : (3:ℤ) ≠ 0)] at ht
  rw [he,cast_diff (fun x => (heightPoly r).eval x)]
  unfold heightPoly
  rw [ht]
  simp

theorem exact_difference {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n) {r : ℕ} (hr : ps.length = r+1) (k : ℕ) :
    inc^[r+1] (shellWalk ps n) k = 3^r * ((r+1).factorial:ℤ) * mass n := by
  have he : (fun j => 3*shellWalk ps n j - 2*diff n) =
      (fun j : ℕ => mass n * (3*(j:ℤ)+1)^(r+1)+0) := by
    funext j
    rw [shellWalk,(count_grid hi hf j).1,hr]
    ring
  have h := congrArg (fun f => inc^[r+1] f k) he
  simp only [sub_eq_add_neg,scale_diff,top_diff] at h
  rw [pow_succ] at h
  linarith only [h]

theorem higher_difference {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n) {r : ℕ} (hr : ps.length = r+1) (k : ℕ) :
    inc^[r+2] (shellWalk ps n) k = 0 := by
  rw [Function.iterate_succ_apply']
  change inc^[r+1] (shellWalk ps n) (k+1) - inc^[r+1] (shellWalk ps n) k = 0
  rw [exact_difference hi hf hr,exact_difference hi hf hr,sub_self]

theorem exact_order (r K n : ℕ) (hn : 0 < n) (hm : 0 < mass n) :
    ∃ ps : List ℕ, ps.length = r+1 ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
    ∀ k, diff (level ps n k) = diff n ∧
         0 < inc^[r+1] (shellWalk ps n) k ∧ inc^[r+2] (shellWalk ps n) k = 0 := by
  obtain ⟨ps,hp,hi,hk,hf,hw⟩ := any_order n hn (r+1) K
  refine ⟨ps,hp,hi,hk,fun k => ⟨(hw k).1,?_,higher_difference hi hf hp k⟩⟩
  rw [exact_difference hi hf hp]
  have hpos := Nat.factorial_pos (r+1)
  positivity

#print axioms top_diff
#print axioms exact_difference
#print axioms higher_difference
#print axioms exact_order
end FieldTarget.CylinderThesis.Ellipse
