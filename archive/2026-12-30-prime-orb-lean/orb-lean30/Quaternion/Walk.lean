import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open Polynomial
noncomputable section
namespace OrbWalk30
abbrev Q := Quaternion ℝ
def energy (p : Q) := p.imI^2 + p.imJ^2 + p.imK^2
def cross (p q : Q) : Q :=
  ⟨0, p.imJ*q.imK-p.imK*q.imJ, p.imK*q.imI-p.imI*q.imK, p.imI*q.imJ-p.imJ*q.imI⟩
-- The head is the last step, so the actual ordered product uses reverse.
def prod (l : List Q) : Q[X] := (l.reverse.map (fun q => 1 + C q * X)).prod
def twiceArea : List Q → Q
  | [] => 0
  | q :: l => twiceArea l + cross l.sum q

theorem coeffs (l : List Q) (h : ∀ q ∈ l, q.re = 0) :
    (prod l).coeff 0 = 1 ∧ (prod l).coeff 1 = l.sum ∧
    (prod l).coeff 2 = (⟨((l.map energy).sum - energy l.sum)/2, 0, 0, 0⟩ : Q) +
      twiceArea l ∧ l.sum.re = 0 := by
  induction l with
  | nil => have he : prod [] = 1 := rfl
           rw [he, coeff_one, coeff_one, coeff_one]
           simp [twiceArea, energy, Quaternion.ext_iff]
  | cons q l ih =>
    obtain ⟨h0,h1,h2,hr⟩ := ih (fun p hp => h p (by simp [hp]))
    have hq := h q (by simp)
    have he : prod (q :: l) = prod l + prod l * C q * X := by
      simp [prod, mul_add, mul_assoc]
    rw [he]
    simp only [coeff_add, coeff_mul_X_zero, coeff_mul_X _ 1, coeff_mul_X _ 0, coeff_mul_C, h0,h1,h2,add_zero,one_mul,
      List.sum_cons,List.map_cons,twiceArea]
    refine ⟨trivial, add_comm _ _, ?_, ?_⟩
    · ext <;> simp [cross, energy, hr, hq] <;> ring
    · simp [hr,hq]

theorem closed_walk (l : List Q) (h : ∀ q ∈ l, q.re = 0) (hc : l.sum = 0) :
    (prod l).coeff 1 = 0 ∧
    (prod l).coeff 2 = (⟨(l.map energy).sum/2, 0, 0, 0⟩ : Q) + twiceArea l := by
  obtain ⟨_,h1,h2,_⟩ := coeffs l h
  exact ⟨h1.trans hc, by simpa [hc,energy] using h2⟩
#print axioms coeffs
#print axioms closed_walk
end OrbWalk30

