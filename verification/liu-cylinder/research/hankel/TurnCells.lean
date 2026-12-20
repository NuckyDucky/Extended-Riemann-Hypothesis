import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Every cell chooses an empty mark or one layer. A site survives if its
own mark agrees and its successor is empty. A nonzero edge sees four
different marks. In particular the argument permits either sign on edges.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnCells
open Finset

variable {ι γ α : Type*} [Fintype γ] [DecidableEq γ] [Fintype α] [DecidableEq α]

def pay (p : α → ℝ) : Option α → ℝ
  | none => 1/2
  | some j => p j / 2

def law (p : α → ℝ) (x : γ → Option α) : ℝ := ∏ c, pay p (x c)

omit [DecidableEq α] in
theorem pay_unit {p : α → ℝ} (hp : ∑ j, p j = 1) :
    ∑ v, pay p v = 1 := by
  rw [Fintype.sum_option]
  simp only [pay,← sum_div,hp]
  norm_num

omit [DecidableEq γ] [Fintype α] [DecidableEq α] in
theorem law_nonneg {p : α → ℝ} (hp : ∀ j, 0 ≤ p j) (x : γ → Option α) :
    0 ≤ law p x := by
  apply prod_nonneg
  intro c _
  cases x c with
  | none => norm_num [pay]
  | some j => exact div_nonneg (hp j) (by norm_num)

def localTest (u v : γ) (k : α) (c : γ) (y : Option α) : ℝ :=
  if c = u then (if y = some k then 1 else 0)
  else if c = v then (if y = none then 1 else 0) else 1

def mark (u v : γ) (k : α) (x : γ → Option α) : ℝ :=
  if x u = some k ∧ x v = none then 1 else 0

omit [Fintype α] in
theorem product_test (u v : γ) (k : α) (x : γ → Option α) (hne : u ≠ v) :
    (∏ c, localTest u v k c (x c)) = mark u v k x := by
  rw [← mul_prod_erase _ _ (mem_univ u),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hne,mem_univ v⟩)]
  have h : (∏ c ∈ (univ.erase u).erase v, localTest u v k c (x c)) = 1 := by
    apply prod_eq_one
    intro c hc
    simp only [mem_erase] at hc
    simp [localTest,hc.1,hc.2.1]
  rw [h]
  simp only [localTest,mark,Ne.symm hne,↓reduceIte]
  split_ifs <;> simp_all

omit [DecidableEq α] in
theorem expect_prod (p : α → ℝ) (f : γ → Option α → ℝ) :
    (∑ x, law p x * ∏ c, f c (x c)) = ∏ c, ∑ w, pay p w * f c w := by
  simp only [law, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : γ => Option α)
    (fun c w => pay p w * f c w)).symm

theorem marginal {p : α → ℝ} (hp : ∑ j, p j = 1)
    (u v : γ) (k : α) (hne : u ≠ v) :
    (∑ x, law p x * mark u v k x) = p k / 4 := by
  simp_rw [← product_test u v k _ hne]
  rw [expect_prod]
  let f (c : γ) := ∑ w, pay p w * localTest u v k c w
  have a : f u = p k / 2 := by simp [f,localTest,pay]
  have b : f v = 1/2 := by simp [f,localTest,Ne.symm hne,pay]
  have ht : (∏ c ∈ (univ.erase u).erase v, f c) = 1 := by
    apply prod_eq_one
    intro c hc
    simp only [mem_erase] at hc
    simp [f,localTest,hc.1,hc.2.1,pay_unit hp]
  change ∏ c, f c = _
  rw [← mul_prod_erase _ f (mem_univ u),
      ← mul_prod_erase _ f (mem_erase.mpr ⟨Ne.symm hne,mem_univ v⟩),ht,a,b]
  ring

theorem independent {p : α → ℝ} (hp : ∑ j, p j = 1)
    (u v s t : γ) (k j : α)
    (huv : u ≠ v) (hst : s ≠ t) (hus : u ≠ s) (hut : u ≠ t)
    (hvs : v ≠ s) (hvt : v ≠ t) :
    (∑ x, law p x * (mark u v k x * mark s t j x)) = p k / 4 * (p j / 4) := by
  rw [← marginal hp u v k huv,← marginal hp s t j hst]
  simp_rw [← product_test u v k _ huv,← product_test s t j _ hst]
  simp only [← prod_mul_distrib,expect_prod]
  rw [expect_prod p (fun c w => localTest u v k c w * localTest s t j c w)]
  apply prod_congr rfl
  intro c _
  by_cases hc : c = u ∨ c = v
  · have hs : c ≠ s := by rcases hc with rfl|rfl <;> assumption
    have ht : c ≠ t := by rcases hc with rfl|rfl <;> assumption
    have off : ∀ y, localTest s t j c y = 1 := by intro y; simp [localTest,hs,ht]
    simp [off,pay_unit hp]
  · push Not at hc
    have off : ∀ y, localTest u v k c y = 1 := by intro y; simp [localTest,hc.1,hc.2]
    simp [off,pay_unit hp]

end FieldTarget.CylinderThesis.TurnCells
