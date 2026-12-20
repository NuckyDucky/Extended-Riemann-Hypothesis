import TurnTail
import TurnSampling

/-!
A geometric stack of nonnegative heights. Each member of a layer
uses the same original energy e i before scaling.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnStack
open Finset Filter Topology TurnCells

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]

def block (w : ℕ → ι → ℕ → ι → ℝ) (a b : ℕ) : ℝ :=
  ∑ i, ∑ j, w a i b j

def edge {n : ℕ} (w : ℕ → ι → ℕ → ι → ℝ) (A B : Fin n × ι) : ℝ :=
  w A.1 A.2 B.1 B.2

def level {n : ℕ} (q : ℝ) (a : Fin n) := q^a.val / geom q n

theorem level_sum {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    ∑ a : Fin n, level q a = 1 := by
  unfold level
  rw [← sum_div,Fin.sum_univ_eq_sum_range (fun i => q^i)]
  exact div_self (geom_pos hq hn).ne'

theorem level_cost {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) (e : ι → ℝ) :
    cost (fun A : Fin n × ι => e A.2) (fun A => level q A.1) = ∑ i, e i := by
  rw [cost,Fintype.sum_prod_type]
  simp only [← sum_mul,← mul_sum,level_sum hq hn,mul_one]

theorem level_form {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n)
    (w : ℕ → ι → ℕ → ι → ℝ) :
    stack q (block w) n =
      geom q n ^ 2 * form (edge (n:=n) w) (fun A => level q A.1) := by
  have hz := (geom_pos hq hn).ne'
  simp only [stack,block,form,edge,level,Fintype.sum_prod_type,mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  field_simp

/-- Only the marked, separated lists carry the bound D. -/
theorem head {q : ℝ} (hq : 0 < q) (hr : q < 1) {n : ℕ} (hn : 0 < n)
    (u v : Fin n × ι → γ) (hu : ∀ i, u i ≠ v i)
    (w : ℕ → ι → ℕ → ι → ℝ) (e : ι → ℝ) (he : ∀ i, 0 ≤ e i) {D : ℝ} (hd : 0 ≤ D)
    (hfar : ∀ A B : Fin n × ι, edge w A B ≠ 0 →
      u A ≠ u B ∧ u A ≠ v B ∧ v A ≠ u B ∧ v A ≠ v B)
    (h : ∀ x, form (edge w) (picked u v Prod.fst x) ≤
              D * cost (fun A => e A.2) (picked u v Prod.fst x)) :
    stack q (block w) n ≤ (4/(1-q)^2)*D*∑ i, e i := by
  have h0 := geom_pos hq hn
  have hp (a : Fin n) : 0 ≤ level q a := div_nonneg (pow_pos hq _).le h0.le
  have ha := upper (level_sum hq hn) hp u v Prod.fst hu (edge w) (fun A => e A.2) D hfar h
  rw [level_cost hq hn e] at ha
  rw [level_form hq hn w]
  have hn' : 0 ≤ ∑ i, e i := sum_nonneg fun i _ => he i
  calc
    _ ≤ geom q n ^ 2 * (4*D*∑ i, e i) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ (1/(1-q))^2 * (4*D*∑ i, e i) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le (geom_le hq hr n) 2) (by positivity)
    _ = _ := by rw [div_pow];ring

/-- Combine the head and tail. K is the whole centered list paired
against a translated copy. The mixed differences are sums of the
individual signed triangle readings w. -/
theorem from_turns {q C : ℝ} (K : ℕ → ℕ → ℝ) (hq : 0 < q) (hr : q ≤ 3/8)
    (hdiag : ∀ n, K n n = K 0 0)
    (hlim : Tendsto (fun n => q^n*(K n 0 + K 0 n)) atTop (𝓝 0))
    (hc : 0 ≤ C) (hlin : ∀ a b : ℕ, mixed q K a b ≤ C*(1+a+b))
    {n : ℕ} (hn : 0 < n) (u v : Fin n × ι → γ) (hu : ∀ i, u i ≠ v i)
    (w : ℕ → ι → ℕ → ι → ℝ) (hw : mixed q K = block w)
    (e : ι → ℝ) (he : ∀ i, 0 ≤ e i) {D : ℝ} (hd : 0 ≤ D)
    (hfar : ∀ A B : Fin n × ι, edge w A B ≠ 0 →
      u A ≠ u B ∧ u A ≠ v B ∧ v A ≠ u B ∧ v A ≠ v B)
    (h : ∀ x, form (edge w) (picked u v Prod.fst x) ≤
              D * cost (fun A => e A.2) (picked u v Prod.fst x)) :
    K 0 0 ≤ (4/(1-q)^2)*D*(∑ i, e i) + 32*C*(3/4)^n := by
  refine transfer K hq hr hdiag hlim hc hlin ?_
  rw [hw]
  exact head hq (by linarith) hn u v hu w e he hd hfar h

#print axioms head
#print axioms from_turns

end FieldTarget.CylinderThesis.TurnStack
