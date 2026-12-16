import CylinderRankSigned

/-! Integer interpolation beyond the last node. A basis vector at
an odd integer has a common sign there, determined by the parity of
the final node. Keeping the composite nodes is essential to this count. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset Polynomial
open scoped Classical

def grid (W : ℕ) := Icc 2 W

def point (t n : ℕ) : ℝ := Real.log (n:ℝ) ^ (6*t)

theorem point_lt {t i j : ℕ} (ht : 0 < t) (hi : 2 ≤ i) (hij : i < j) :
    point t i < point t j := by
  have h : 1 ≤ (i:ℝ) := by exact_mod_cast show 1 ≤ i by omega
  have hl : Real.log (i:ℝ) < Real.log (j:ℝ) :=
    Real.log_lt_log (by linarith) (by exact_mod_cast hij)
  exact pow_lt_pow_left₀ hl (Real.log_nonneg h) (by omega : 6*t ≠ 0)

theorem point_inj {t : ℕ} (ht : 0 < t) (W : ℕ) : Set.InjOn (point t) (grid W) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((point_lt ht (mem_Icc.mp hi).1 h).ne he).elim
  · exact h
  · exact ((point_lt ht (mem_Icc.mp hj).1 h).ne he.symm).elim

theorem basis_sign {t p W n : ℕ} (ht : 0 < t) (hp : p ∈ grid W) (hn : W < n) :
    0 ≤ (-1:ℝ)^(W-p) * (Lagrange.basis (grid W) (point t) p).eval (point t n) := by
  obtain ⟨hp₂,hpw⟩ := mem_Icc.mp hp
  have hs : (grid W).erase p = Ico 2 p ∪ Ioc p W := by
    ext i
    simp only [grid,mem_erase,mem_Icc,mem_union,mem_Ico,mem_Ioc]
    omega
  have hd : Disjoint (Ico 2 p) (Ioc p W) := by
    refine disjoint_left.mpr fun i hl hr => ?_
    exact (mem_Ico.mp hl).2.not_ge (mem_Ioc.mp hr).1.le
  let g := fun j => (Lagrange.basisDivisor (point t p) (point t j)).eval (point t n)
  have hl : 0 ≤ ∏ j ∈ Ico 2 p, g j := by
    refine prod_nonneg fun j hj => ?_
    obtain ⟨hj₂,hjp⟩ := mem_Ico.mp hj
    simp only [g,Lagrange.basisDivisor,eval_mul,eval_sub,eval_X,eval_C]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (point_lt ht hj₂ hjp).le))
      (sub_nonneg.mpr (point_lt ht hj₂ (by omega : j < n)).le)
  have hr : 0 ≤ ∏ j ∈ Ioc p W, (-1:ℝ) * g j := by
    refine prod_nonneg fun j hj => ?_
    obtain ⟨hpj,hjw⟩ := mem_Ioc.mp hj
    rw [neg_one_mul,neg_nonneg]
    simp only [g,Lagrange.basisDivisor,eval_mul,eval_sub,eval_X,eval_C]
    exact mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (sub_nonpos.mpr (point_lt ht hp₂ hpj).le))
      (sub_nonneg.mpr (point_lt ht (by omega : 2 ≤ j) (by omega : j < n)).le)
  rw [prod_mul_distrib,prod_const,Nat.card_Ioc] at hr
  rw [Lagrange.basis,eval_prod,hs,prod_union hd,mul_left_comm]
  exact mul_nonneg hl hr

theorem odd_basis {t p W n : ℕ} (ht : 0 < t) (hp : p ∈ grid W)
    (ho : Odd p) (hn : W < n) :
    (-1:ℝ)^W * (Lagrange.basis (grid W) (point t) p).eval (point t n) ≤ 0 := by
  have he : (-1:ℝ)^W = -((-1:ℝ)^(W-p)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (mem_Icc.mp hp).2, pow_add, ho.neg_one_pow]
    ring
  rw [he,neg_mul,neg_nonpos]
  exact basis_sign ht hp hn

theorem odd_interpolant {t W n : ℕ} (ht : 0 < t) (hn : W < n) (w : ℕ → ℝ)
    (hw : ∀ i ∈ grid W, 0 ≤ w i) (ho : ∀ i ∈ grid W, w i ≠ 0 → Odd i) :
    (-1:ℝ)^W * (Lagrange.interpolate (grid W) (point t) w).eval (point t n) ≤ 0 := by
  rw [Lagrange.interpolate_apply,eval_finsetSum,mul_sum]
  refine sum_nonpos fun i hi => ?_
  rw [eval_mul,eval_C,mul_left_comm]
  by_cases h : w i = 0
  · rw [h,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (odd_basis ht hi (ho i hi h) hn)

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms basis_sign
#print axioms odd_interpolant
