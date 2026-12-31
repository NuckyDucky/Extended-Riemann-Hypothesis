import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace PrimeOrb.Cheb31
open Polynomial Polynomial.Chebyshev Real Finset

def mean (N : ℕ) (P : ℝ[X]) : ℝ :=
  (∑ j ∈ range N, (P.eval (3+4*cos ((j:ℝ)*π/N)) + P.eval (3-4*cos ((j:ℝ)*π/N)))) / (2*N)

lemma expand {N : ℕ} (P : ℝ[X]) (hp : P.degree ≤ N) :
    ∃ b : ℕ → ℝ, ∀ x : ℝ, P.eval (3-4*cos x) =
      ∑ k ∈ range (N+1), b k * cos ((k:ℝ)*x) := by
  let S := chebyshevTSequence ℝ
  let Q : ℝ[X] := C 3 - C 4 * X
  have hq : Q.natDegree ≤ 1 := by unfold Q; compute_degree!
  have h : P.comp Q ∈ degreeLE ℝ N := by
    rw [mem_degreeLE,← natDegree_le_iff_degree_le]
    have h' := natDegree_le_of_degree_le hp
    exact natDegree_comp_le.trans ((Nat.mul_le_mul h' hq).trans (by simp))
  have hs : ∀ i ≤ N, IsUnit (S i).leadingCoeff :=
    fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))
  have he : Set.Iic N = (↑(range (N+1)) : Set ℕ) := by ext i; simp
  rw [← S.span_degreeLE hs,he] at h
  obtain ⟨b,hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp h
  refine ⟨b,fun x => ?_⟩
  have eq := congrArg (evalRingHom (cos x)) hb
  rw [map_sum] at eq
  change (∑ i ∈ range (N+1), (evalRingHom (cos x)) (b i • T ℝ (i:ℤ))) = _ at eq
  simpa [eval_comp,Q,smul_eq_C_mul,T_real_cos] using eq.symm

set_option maxHeartbeats 900000
lemma grid_zero {N k : ℕ} (hn : 0<N) (hk : 0<k) (hle : k ≤ N) :
    ∑ j ∈ range (N+N), cos ((k:ℝ)*((j:ℝ)*π/N)) = 0 := by
  let a := (k:ℝ)*π/N
  have hp : 0<a := by unfold a; positivity
  have hle' : a ≤ π := by
    unfold a
    rw [div_le_iff₀ (by positivity),mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) pi_pos.le
  have hs : 0<sin (a/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have he : ((N+N:ℕ):ℝ)*a/2=k*π := by
    unfold a
    push_cast
    field_simp
    ring
  apply mul_left_cancel₀ hs.ne'
  have e := Real.sin_mul_sum_cos (N+N) a 0
  rw [he,Real.sin_nat_mul_pi,zero_mul] at e
  rw [mul_zero,← e]
  apply congrArg (fun b : ℝ => sin (a/2)*b)
  refine sum_congr rfl ?_
  intro j _
  apply congrArg cos
  unfold a
  ring

lemma grid_mean {N : ℕ} (hn : 0<N) (P : ℝ[X]) :
    mean N P = (∑ j ∈ range (N+N), P.eval (3-4*cos ((j:ℝ)*π/N)))/(2*N) := by
  unfold mean
  rw [sum_range_add,← sum_add_distrib]
  apply congrArg (fun b : ℝ => b/(2*N))
  refine sum_congr rfl ?_
  intro j _
  have e : ((N+j:ℕ):ℝ)*π/N=j*π/N+π := by
    push_cast
    field_simp
    ring
  rw [e,cos_add_pi,mul_neg,sub_neg_eq_add,add_comm]

theorem modes {N : ℕ} (hn : 0 < N) (P : ℝ[X]) (hp : P.degree ≤ N) :
    ∃ a : ℕ → ℝ, ∀ x : ℝ, P.eval (3 - 4 * cos x) =
      mean N P + ∑ k ∈ Finset.range N, a k * cos (((k:ℝ)+1)*x) := by
  obtain ⟨b,hb⟩ := expand P hp
  have e : mean N P=b 0 := by
    rw [grid_mean hn]
    simp_rw [hb]
    rw [sum_comm,sum_range_succ']
    have h : (∑ k ∈ range N, ∑ j ∈ range (N+N),
        b (k+1)*cos (((k+1:ℕ):ℝ)*((j:ℝ)*π/N)))=0 := by
      apply sum_eq_zero
      intro k hk
      rw [← mul_sum,grid_zero hn (Nat.succ_pos k) (mem_range.mp hk),mul_zero]
    rw [h,zero_add]
    simp only [Nat.cast_zero,zero_mul,cos_zero,mul_one,sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
    field_simp
    <;> ring
  refine ⟨fun k => b (k+1),fun x => ?_⟩
  rw [hb,e,sum_range_succ',add_comm]
  simp

#print axioms expand
#print axioms grid_zero
#print axioms grid_mean
#print axioms modes

end PrimeOrb.Cheb31
