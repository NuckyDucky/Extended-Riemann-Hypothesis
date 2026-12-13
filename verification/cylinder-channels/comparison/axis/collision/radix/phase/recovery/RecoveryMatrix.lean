import PrefixLimit
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Recover coefficients without using previous estimates

The data vector for order k uses the indices n, 2n, ..., (k+1)n.
The inverse matrix depends only on k. Reading its last row cancels
every lower Taylor monomial simultaneously.
-/
noncomputable section
namespace FieldTarget.Recovery
open Filter Topology Matrix
open Prefix (x)

def node {k : ℕ} (i : Fin (k+1)) : ℂ := -((i.val.succ : ℂ)⁻¹)

def table (k : ℕ) := vandermonde (@node k)

def data (k n : ℕ) (u : ℕ → ℂ) (i : Fin (k+1)) := u (i.val.succ*n)

def extract (k n : ℕ) (u : ℕ → ℂ) :=
  (n:ℂ)^k * ((table k)⁻¹ *ᵥ data k n u) (Fin.last k)

def sectionSum (c : ℕ → ℂ) (k n : ℕ) :=
  ∑ j ∈ Finset.range (k+1), c j * (x n-1)^j

theorem node_injective (k : ℕ) : Function.Injective (@node k) := by
  intro i j h
  have hv : (i.val.succ:ℂ) = j.val.succ := inv_injective (neg_injective h)
  apply Fin.ext
  exact Nat.succ.inj (Nat.cast_injective (R := ℂ) hv)

theorem inverse (k : ℕ) : (table k)⁻¹ * table k = 1 := by
  apply Matrix.nonsing_inv_mul
  apply (table k).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  have he : (table k) *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (v := u-v) (node_injective k) (fun i => congrFun he i))

theorem shift {k : ℕ} (n : ℕ) (i : Fin (k+1)) :
    x (i.val.succ*n) - 1 = node i * (n:ℂ)⁻¹ := by
  simp only [Prefix.x,Prefix.point,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_mul,Nat.cast_mul,node]
  rw [mul_inv,neg_mul,sub_right_comm,sub_self,zero_sub]

theorem evaluate (c : ℕ → ℂ) (k n : ℕ) :
    data k n (sectionSum c k) =
      table k *ᵥ (fun j : Fin (k+1) => c j.val * ((n:ℂ)⁻¹)^j.val) := by
  funext i
  rw [data,sectionSum,← Fin.sum_univ_eq_sum_range]
  simp only [table,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,shift,mul_pow]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem exact_row (c : ℕ → ℂ) (k n : ℕ) (hn : 0 < n) :
    extract k n (sectionSum c k) = c k := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [extract,evaluate,Matrix.mulVec_mulVec,inverse,Matrix.one_mulVec]
  simp only [Fin.val_last,inv_pow]
  rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero k h),mul_one]

theorem difference (c : ℕ → ℂ) (u : ℕ → ℂ) (k n : ℕ) (hn : 0 < n) :
    extract k n u - c k = ∑ i : Fin (k+1), (table k)⁻¹ (Fin.last k) i *
      ((n:ℂ)^k * (u (i.val.succ*n) - sectionSum c k (i.val.succ*n))) := by
  calc
    _ = extract k n u - extract k n (sectionSum c k) := by rw [exact_row c k n hn]
    _ = _ := by
      simp only [extract,Matrix.mulVec,dotProduct,data]
      rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)

end FieldTarget.Recovery
end

#print axioms FieldTarget.Recovery.node_injective
#print axioms FieldTarget.Recovery.inverse
#print axioms FieldTarget.Recovery.shift
#print axioms FieldTarget.Recovery.evaluate
#print axioms FieldTarget.Recovery.exact_row
#print axioms FieldTarget.Recovery.difference
