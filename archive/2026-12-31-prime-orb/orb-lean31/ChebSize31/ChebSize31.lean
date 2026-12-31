import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

noncomputable section
namespace PrimeOrb.Cheb31
open Polynomial Polynomial.Chebyshev Real Finset

def mean (N : ℕ) (P : ℝ[X]) : ℝ :=
  (∑ j ∈ range N, (P.eval (3+4*cos ((j:ℝ)*π/N)) + P.eval (3-4*cos ((j:ℝ)*π/N)))) / (2*N)
def Cn (N : ℕ) : ℝ := mean N (T ℝ N)

theorem interval (N : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    |(T ℝ N).eval x| ≤ 1 :=
  abs_eval_T_real_le_one _ (abs_le.mpr ⟨hl,hu⟩)

theorem lower (N : ℕ) {x : ℝ} (hx : -1 ≤ x) : -1 ≤ (T ℝ N).eval x := by
  rcases le_total x 1 with h|h
  · exact (abs_le.mp (interval N hx h)).1
  · exact le_trans (by norm_num : (-1:ℝ) ≤ 1) (one_le_eval_T_real _ h)

theorem endpoint (N : ℕ) (hN : 1 ≤ N) :
    (T ℝ N).eval 7 + 1 ≤ (2*(N:ℝ)) * (Cn N + 1) := by
  let f (j : ℕ) := (T ℝ N).eval (3+4*cos ((j:ℝ)*π/N)) +
    (T ℝ N).eval (3-4*cos ((j:ℝ)*π/N))
  have hf (j : ℕ) (_ : j ∈ range N) : 0 ≤ f j + 2 := by
    have ha : -1 ≤ 3+4*cos ((j:ℝ)*π/N) := by linarith [neg_one_le_cos ((j:ℝ)*π/N)]
    have hb : -1 ≤ 3-4*cos ((j:ℝ)*π/N) := by linarith [cos_le_one ((j:ℝ)*π/N)]
    unfold f
    linarith [lower N ha,lower N hb]
  have h0 : (T ℝ N).eval 7 + 1 ≤ f 0 + 2 := by
    have hl := lower N (le_refl (-1:ℝ))
    norm_num [f] at hl ⊢
    linarith
  have hs : f 0 + 2 ≤ ∑ j ∈ range N, (f j + 2) :=
    single_le_sum hf (mem_range.mpr hN)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  apply (h0.trans hs).trans
  change _ ≤ (2*(N:ℝ)) * ((∑ j ∈ range N, f j)/(2*N) + 1)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_add,
    mul_div_cancel₀ _ (by positivity : (2:ℝ)*N ≠ 0)]
  exact le_of_eq (by ring)

theorem step (n : ℕ) : 7 * (T ℝ n).eval 7 ≤ (T ℝ ((n : ℤ)+1)).eval 7 := by
  induction n with
  | zero => norm_num [T_zero,T_one]
  | succ n ih =>
    rw [Nat.cast_succ,add_assoc,show (1:ℤ)+1=2 by norm_num,T_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat]
    linarith [one_le_eval_T_real (n:ℤ) (by norm_num : (1:ℝ) ≤ 7)]

theorem growth (N : ℕ) : (7:ℝ)^N ≤ (T ℝ N).eval 7 := by
  induction N with
  | zero => norm_num [T_zero]
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [step n]

theorem one_lt_Cn (N : ℕ) (hN : 1 ≤ N) : 1 < Cn N := by
  have hg : 1 + 6*(N:ℝ) ≤ (7:ℝ)^N := by
    clear hN
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  by_contra! h
  nlinarith [growth N,endpoint N hN,Nat.cast_nonneg (α := ℝ) N]

#print axioms interval
#print axioms lower
#print axioms endpoint
#print axioms step
#print axioms growth
#print axioms one_lt_Cn
end PrimeOrb.Cheb31
end

