import CylinderTwelve
import Mathlib.Tactic

/-! Liu pp.94–98 on the existing 12-column matrix. x holds class totals,
so multiplicity is used in inversion, not a second time in the transform.
The formulas work separately on real and imaginary parts of an FFT bin. -/
noncomputable section
namespace CylinderBand.Twelve.Liu
open Finset
def first : Idx := (0,0)
def read (x : Idx → ℝ) (k : Idx) := ∑ i, x i * M i k

theorem col0 (i : Idx) : M i first = 1 := by
  rcases i with ⟨r,s⟩
  fin_cases r <;> fin_cases s <;> norm_num [M,Matrix.kroneckerMap_apply,first,Q,A]

theorem total (x : Idx → ℝ) : read x first = ∑ i, x i := by simp [read,col0]

theorem inverse (x : Idx → ℝ) (i : Idx) :
    multiplicity i * (∑ k, M i k * read x k) = 24*x i := by
  have hn : multiplicity i ≠ 0 := by
    rcases i with ⟨r,s⟩
    fin_cases s <;> norm_num [multiplicity]
  have H (j : Idx) : ∑ k, M i k * M j k =
      if i=j then 24 / multiplicity i else 0 := by
    have h := row_dot i j
    split_ifs at h ⊢
    · rw [(div_eq_iff (by norm_num : (24:ℝ) ≠ 0)).mp h]
      ring
    · linarith
  unfold read
  have expand (k : Idx) : M i k * (∑ j, x j * M j k) = ∑ j, M i k * (x j * M j k) := by rw [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have term (j : Idx) : (∑ k, M i k * (x j * M j k)) =
      x j * (if i=j then 24 / multiplicity i else 0) := by
    rw [← H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [term]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true]
  field_simp

set_option maxHeartbeats 6000000 in
theorem regular (k : Idx) : read multiplicity k = if k=first then 24 else 0 := by
  rcases k with ⟨r,s⟩
  fin_cases r <;> fin_cases s <;>
    norm_num [read,Fintype.sum_prod_type,Fin.sum_univ_succ,multiplicity,M,
      Matrix.kroneckerMap_apply,Q,A,first]

theorem kernel (x : Idx → ℝ) :
    (∀ k, k ≠ first → read x k = 0) ↔
    ∀ i, 24*x i = multiplicity i * ∑ j, x j := by
  constructor
  · intro h i
    rw [← inverse x i,← total x]
    congr 1
    rw [Finset.sum_eq_single first]
    · rw [col0,one_mul]
    · intro k _ hk
      rw [h k hk,mul_zero]
    · simp
  · intro h k hk
    have e : 24*read x k = (∑ j, x j)*read multiplicity k := by
      unfold read
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,h]
      ring
    rw [regular,ite_eq_right hk,mul_zero] at e
    linarith

theorem eleven (x y : Idx → ℝ) :
    (∀ k, k ≠ first → read x k = read y k) ↔
    ∀ i, 24*(x i-y i) = multiplicity i * ((∑ j, x j) - ∑ j, y j) := by
  simpa only [read,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero] using kernel (x-y)

theorem restore (x y : Idx → ℝ) (ht : (∑ j, x j) = ∑ j, y j)
    (he : ∀ k, k ≠ first → read x k = read y k) : x=y := by
  funext i
  have h := (eleven x y).mp he i
  rw [ht,sub_self,mul_zero] at h
  linarith
end CylinderBand.Twelve.Liu
end
open CylinderBand.Twelve.Liu
#print axioms inverse
#print axioms regular
#print axioms kernel
#print axioms eleven
#print axioms restore
