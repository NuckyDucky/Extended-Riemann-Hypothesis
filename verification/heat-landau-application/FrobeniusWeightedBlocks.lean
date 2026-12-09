import PrimePowerReturnCycles

namespace ERH.ExternalResearch
open Finset
open scoped BigOperators Classical

/-- The negative sign is the sign of the logarithmic derivative coefficient,
before multiplication by log p. -/
def signedReturnSum (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (3*N), -(traceFromReturns 1 3 (k+1):ℝ)*w (k+1)

def signedTriple (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  w (3*j+1) + w (3*j+2) - 2*w (3*j+3)

theorem trace_three_one (j : ℕ) : traceFromReturns 1 3 (3*j+1) = -1 := by
  have h : ¬ 3 ∣ 3*j+1 := by omega
  simp [traceFromReturns,h]

theorem trace_three_two (j : ℕ) : traceFromReturns 1 3 (3*j+2) = -1 := by
  have h : ¬ 3 ∣ 3*j+2 := by omega
  simp [traceFromReturns,h]

theorem trace_three_three (j : ℕ) : traceFromReturns 1 3 (3*j+3) = 2 := by
  have h : 3 ∣ 3*j+3 := by omega
  simp [traceFromReturns,h]

theorem signedReturnSum_blocks (w : ℕ → ℝ) (N : ℕ) :
    signedReturnSum w N = ∑ j ∈ Finset.range N, signedTriple w j := by
  induction N with
  | zero => simp [signedReturnSum]
  | succ N ih =>
    unfold signedReturnSum at ih ⊢
    rw [show 3*(N+1) = 3*N+3 by omega,Finset.sum_range_add,ih,Finset.sum_range_succ]
    have he : (∑ k ∈ Finset.range 3,
        -(traceFromReturns 1 3 (3*N+k+1):ℝ)*w (3*N+k+1)) = signedTriple w N := by
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
      simp only [Finset.range_zero,Finset.sum_empty,add_zero,zero_add]
      rw [show 3*N+1+1 = 3*N+2 by omega,show 3*N+2+1 = 3*N+3 by omega,
        trace_three_one,trace_three_two,trace_three_three]
      norm_num [signedTriple]
      <;> ring
    simpa only [he]

theorem signedTriple_bounds {w : ℕ → ℝ} (hw : Antitone w) (j : ℕ) :
    0 ≤ signedTriple w j ∧
      signedTriple w j ≤ 2*(w (3*j+1)-w (3*(j+1)+1)) := by
  have h12 := hw (show 3*j+1 ≤ 3*j+2 by omega)
  have h23 := hw (show 3*j+2 ≤ 3*j+3 by omega)
  have h34 := hw (show 3*j+3 ≤ 3*(j+1)+1 by omega)
  unfold signedTriple
  constructor <;> linarith

/-- Uniform bound independent of the number of full three-cycle blocks. -/
theorem signedReturnSum_antitone {w : ℕ → ℝ} (hw : Antitone w) (N : ℕ) :
    0 ≤ signedReturnSum w N ∧
      signedReturnSum w N ≤ 2*(w 1-w (3*N+1)) := by
  rw [signedReturnSum_blocks]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨h0,h1⟩ := signedTriple_bounds hw N
    constructor
    · exact add_nonneg ih.1 h0
    · linarith [ih.2,h1]

theorem signedReturnSum_sub (v w : ℕ → ℝ) (N : ℕ) :
    signedReturnSum (fun k => v k-w k) N =
      signedReturnSum v N - signedReturnSum w N := by
  simp only [signedReturnSum,mul_sub,Finset.sum_sub_distrib]

/-- A difference of two decreasing weights retains a signed two-sided budget.
No monotonicity of their difference is assumed. -/
theorem signedReturnSum_difference {v w : ℕ → ℝ} (hv : Antitone v)
    (hw : Antitone w) (N : ℕ) :
    -(2*(w 1-w (3*N+1))) ≤ signedReturnSum (fun k => v k-w k) N ∧
      signedReturnSum (fun k => v k-w k) N ≤ 2*(v 1-v (3*N+1)) := by
  rw [signedReturnSum_sub]
  obtain ⟨hv0,hv1⟩ := signedReturnSum_antitone hv N
  obtain ⟨hw0,hw1⟩ := signedReturnSum_antitone hw N
  constructor <;> linarith

end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.trace_three_one
#print axioms ERH.ExternalResearch.trace_three_two
#print axioms ERH.ExternalResearch.trace_three_three
#print axioms ERH.ExternalResearch.signedReturnSum_blocks
#print axioms ERH.ExternalResearch.signedTriple_bounds
#print axioms ERH.ExternalResearch.signedReturnSum_antitone
#print axioms ERH.ExternalResearch.signedReturnSum_sub
#print axioms ERH.ExternalResearch.signedReturnSum_difference
