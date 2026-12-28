import WidthPartition

/-! ## All possible dilations for a single fixed choice of c and J -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {q n J : ℕ}

def params (q J : ℕ) (hq : 1 ≤ log q) (hj : 100000 ≤ J) : ScaleParams where
  J := J
  J_large := hj
  c := 1/((J:ℝ)*log q)
  c_pos := by
    have a : 0 < J := by omega
    have l := zero_lt_one.trans_le hq
    positivity

theorem all_phases (hq : 1 ≤ log q) (hj : 100000 ≤ J) (hn : 0 < n) :
    ∃ H : Band, RegularH (q^n) ((q^n)^J) (params q J hq hj).c H ∧
      H.carrier = Set.Icc (1/((↑(q^n : ℕ)):ℝ)) ((↑(q^n : ℕ)):ℝ) := by
  let b := q^n
  have q0 : 0 < q := Nat.pos_of_ne_zero (by intro e;rw [e] at hq;norm_num at hq)
  have b0 : 0 < (b:ℝ) := by exact_mod_cast pow_pos q0 n
  have l : 0 < log q := zero_lt_one.trans_le hq
  have j : (1:ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have big := one_le_mul_of_one_le_of_one_le j hq
  have p := zero_lt_one.trans_le big
  have cap : 1/((J:ℝ)*log q) ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one big).trans_eq (by norm_num)
  have logb : log b = n * log q := by unfold b;rw [Nat.cast_pow,log_pow]
  have logm : log ((↑(b^J : ℕ)):ℝ) = ((J:ℝ)*log q)*n := by
    rw [Nat.cast_pow,log_pow,logb];ring
  obtain ⟨H,sz,carrier,len⟩ := partition (-log b) (2*log q) (by positivity) n hn
  rw [show -log b + (n:ℝ)*(2*log q) = log b by linarith only [logb],
    exp_neg,exp_log b0,← one_div] at carrier
  refine ⟨H,⟨carrier.subset,?_,?_,?_⟩,carrier⟩
  · change 1/((J:ℝ)*log q)*log ((↑(b^J : ℕ)):ℝ) ≤ H.card
    rw [sz,logm,← mul_assoc,one_div,inv_mul_cancel₀ p.ne',one_mul]
  · change (H.card:ℝ) ≤ (1/((J:ℝ)*log q))⁻¹ * log ((↑(b^J : ℕ)):ℝ)
    rw [sz,logm,one_div,inv_inv,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le big big)
  · intro i hi
    rw [len i hi]
    exact cap.trans (by linarith only [hq])

#print axioms all_phases
end OrbArithmetic.Sampling
