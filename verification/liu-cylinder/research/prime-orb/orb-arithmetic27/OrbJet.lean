import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

/-!
## Interpolating a requested observation

Compare Baiying Liu, An alternative proof of the extended Riemann hypothesis for
Dedekind zeta functions, HexagonMath 2612.01899v3, Lemma 10.5. Here the fresh
row enters with a minus sign. Nodes in the same class are grouped before
applying the local coefficient map. The result is triangular in the row degree.
-/
namespace OrbArithmetic
open Polynomial
noncomputable section
open scoped Classical

variable {F : Type} [Field F]

def node (S : Finset F) (x : F) (d : ℕ) : F[X] :=
  (C x - X)^d * (Lagrange.basis S id x)^(d+1)

def jet (S : Finset F) (f : F → ℕ) (j d : ℕ) : F[X] :=
  ∑ x ∈ S, if f x = j then node S x d else 0

lemma degree_jet (S : Finset F) (f : F → ℕ) (j d : ℕ) :
    (jet S f j d).natDegree ≤ S.card * (d+1) := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro x hx
  split
  · have h := Finset.card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    unfold node
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow, natDegree_pow, Lagrange.natDegree_basis Function.injective_id.injOn hx]
    have hu : natDegree (C x - X) ≤ 1 := natDegree_sub_le .. |>.trans (by simp)
    have hh : S.card - 1 + 1 = S.card := by omega
    nlinarith [Nat.mul_le_mul_left d hu, congrArg (fun n => n * (d+1)) hh]
  · simp

lemma node_read {S : Finset F} {x : F} (hx : x ∈ S) (y : F) (d r : ℕ) (hr : r ≤ d) :
    ((node S y d).comp (C x - X)).coeff r = if y = x ∧ r = d then 1 else 0 := by
  rw [node, mul_comp, pow_comp, pow_comp]
  by_cases he : y = x
  · subst y
    rw [sub_comp, C_comp, X_comp, sub_sub_cancel, coeff_X_pow_mul']
    rcases hr.eq_or_lt with h|h
    · subst r
      simp only [le_refl, ite_true, tsub_self, and_self, coeff_zero_eq_eval_zero,
        eval_pow, eval_comp, eval_sub, eval_C, eval_X, sub_zero]
      rw [show (Lagrange.basis S id x).eval x = 1 from
        Lagrange.eval_basis_self Function.injective_id.injOn hx, one_pow]
    · simp [h.not_ge, h.ne]
  · have hd : X ∣ (Lagrange.basis S id y).comp (C x - X) := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_C, eval_X, sub_zero]
      exact Lagrange.eval_basis_of_ne (v := id) he hx
    have hz := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd (d+1))
      (((C y - X).comp (C x - X))^d)) r (Nat.lt_succ_of_le hr)
    simpa only [he, false_and, ite_false] using hz

lemma jet_read {S : Finset F} {x : F} (hx : x ∈ S) (f : F → ℕ)
    (j d r : ℕ) (hr : r ≤ d) :
    ((jet S f j d).comp (C x - X)).coeff r = if f x = j ∧ r = d then 1 else 0 := by
  unfold jet
  rw [sum_comp, finsetSum_coeff, Finset.sum_eq_single_of_mem x hx]
  · split
    · rename_i h
      simp [node_read hx x d r hr, h]
    · rename_i h
      simp [h]
  · intro y hy h
    split
    · simp [node_read hx y d r hr, h]
    · simp

lemma translate_coeff (p : F[X]) (x : F) (r : ℕ) :
    (p.comp (C x - X)).coeff r =
      ∑ k ∈ Finset.range (p.natDegree+1), ((C x - X)^k).coeff r * p.coeff k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [sum_comp, finsetSum_coeff]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, mul_comm]

#print axioms jet_read
#print axioms degree_jet
#print axioms translate_coeff
end
end OrbArithmetic

