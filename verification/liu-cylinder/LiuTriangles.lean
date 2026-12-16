import CylinderWeilTrace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-! The translation matrix on the 24 actual permutation-residue pairs.
The quotient label consists of permutation sign and the cyclotomic residue. -/
noncomputable section
namespace FieldTarget.LiuTriangles
open CylinderWeilTrace Finset Matrix
abbrev G := RootPerm × (ZMod 12)ˣ
abbrev End24 := Matrix G G ℝ

def key (g : G) := (Equiv.Perm.sign g.1, g.2)
def avg : End24 := Matrix.of (fun g h => if key g = key h then 1/3 else 0)
def proj : End24 := 1 - avg
def K : End24 := Matrix.of (fun g h =>
  (powerMark (g.1⁻¹ * h.1) (↑(g.2⁻¹ * h.2)) 1 : ℝ))

theorem order : Fintype.card G = 24 := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]
  decide +kernel

theorem relative : K = (-24:ℝ) • proj := by
  ext g h
  simp only [K,of_apply,relative_trace,pow_one,map_mul,map_inv,inv_mul_eq_one,
    Units.val_eq_one,proj,avg,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,
    key,Prod.mk.injEq]
  simp only [Prod.ext_iff]
  by_cases hg : g.1 = h.1
  · by_cases hr : g.2 = h.2 <;> norm_num [hg,hr]
  · by_cases hr : g.2 = h.2 <;> by_cases hs : Equiv.Perm.sign g.1 = Equiv.Perm.sign h.1 <;>
      norm_num [hg,hr,hs]

theorem fibre (g : G) : (∑ h, avg g h) = 1 := by
  have h3 : ∀ a : RootPerm,
      (∑ b : RootPerm, if Equiv.Perm.sign a = Equiv.Perm.sign b then (1:ℕ) else 0) = 3 := by
    decide +kernel
  have hr : (∑ b : RootPerm, if Equiv.Perm.sign g.1 = Equiv.Perm.sign b then (1:ℝ) else 0) = 3 := by
    exact_mod_cast h3 g.1
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ b : RootPerm, if Equiv.Perm.sign g.1 = Equiv.Perm.sign b then (1:ℝ) else 0) / 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases he : Equiv.Perm.sign g.1 = Equiv.Perm.sign b <;> simp [avg,key,he]
    _ = 1 := by rw [hr]; norm_num

theorem idempotent : avg * avg = avg := by
  ext g h
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, avg g k * avg g h := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases he : key g = key k <;> simp [avg,he]
    _ = _ := by rw [← Finset.sum_mul,fibre,one_mul]

theorem proj_sq : proj * proj = proj := by
  rw [proj,sub_mul,mul_sub,mul_sub,idempotent,one_mul,one_mul,mul_one,sub_self,sub_zero]

theorem square : K * K = (-24:ℝ) • K := by
  rw [relative,Matrix.smul_mul,Matrix.mul_smul,proj_sq]

theorem symmetric : projᵀ = proj := by
  ext g h
  simp [proj,avg,Matrix.one_apply,eq_comm]

private theorem rank_trace (A : End24) (ha : A * A = A) : (A.rank : ℝ) = A.trace := by
  have he : IsIdempotentElem A.toLin' := by
    change A.toLin' ∘ₗ A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul,ha]
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr he
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.toLin'_apply', ← hproj.trace,
    Matrix.trace_toLin'_eq]

theorem avg_rank : avg.rank = 8 := by
  have h := rank_trace avg idempotent
  have ht : avg.trace = 8 := by
    simp only [Matrix.trace,Matrix.diag_apply,avg,Matrix.of_apply,ite_true,Finset.sum_const,
      Finset.card_univ,order,nsmul_eq_mul]
    norm_num
  exact_mod_cast h.trans ht

theorem proj_rank : proj.rank = 16 := by
  have h := rank_trace proj proj_sq
  have ht : proj.trace = 16 := by
    rw [proj,trace_sub,trace_one,order,← rank_trace avg idempotent,avg_rank]
    norm_num
  exact_mod_cast h.trans ht

theorem rank_K : K.rank = 16 := by
  rw [relative,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)),proj_rank]

theorem signed_diagonal :
    (1 + (1/24:ℝ) • K).rank = 8 ∧ (1 - (1/24:ℝ) • K).rank = 24 := by
  have hs : (1/24:ℝ) • K = -proj := by rw [relative,smul_smul]; norm_num
  rw [hs,← sub_eq_add_neg,sub_neg_eq_add,show 1 - proj = avg by rw [proj,sub_sub_cancel]]
  refine ⟨avg_rank,?_⟩
  have hi : (1 + proj) * (1 - (1/2:ℝ) • proj) = 1 := by
    rw [add_mul,one_mul,mul_sub,mul_one,Matrix.mul_smul,proj_sq]
    module
  apply le_antisymm
  · exact (Matrix.rank_le_card_height (1 + proj)).trans_eq order
  · have hl := Matrix.rank_mul_le_left (1 + proj) (1 - (1/2:ℝ) • proj)
    rw [hi,Matrix.rank_one,order] at hl
    exact hl

theorem square_bias :
    (∑ g : G, powerMark g.1 (↑g.2) 2) = -192 := by
  have ho : Fintype.card (ZMod 12)ˣ = 4 := by decide +kernel
  have hun : ∀ r : (ZMod 12)ˣ, (r.val:ZMod 12)^2 = 1 := by decide +kernel
  have hm (g : RootPerm) (r : (ZMod 12)ˣ) :
      powerMark g r.val 2 = powerMark g 1 2 := by simp [powerMark,hun r]
  rw [Fintype.sum_prod_type]
  simp only [hm,Finset.sum_const,card_univ,ho,nsmul_eq_mul,← Finset.mul_sum,trace_sums.2]
  norm_num

end FieldTarget.LiuTriangles
#print axioms FieldTarget.LiuTriangles.square
#print axioms FieldTarget.LiuTriangles.rank_K
#print axioms FieldTarget.LiuTriangles.signed_diagonal
#print axioms FieldTarget.LiuTriangles.square_bias
