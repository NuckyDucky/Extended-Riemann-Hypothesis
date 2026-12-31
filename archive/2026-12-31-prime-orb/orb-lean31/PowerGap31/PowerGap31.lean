import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PrimeOrb.PowerGap31
open Real

/-- Positive numerator and denominator, retaining the N+1 improvement. -/
theorem bounded {a : ℝ} (ha : Irrational a) (hlt : a < 1)
    {N : ℕ} (hn : 0 < N) (hl : 1 / ((N:ℝ)+1) < a) :
    ∃ m k : ℕ, 1 ≤ k ∧ k ≤ m ∧ m ≤ N ∧
      0 < |(m:ℝ)*a-k| ∧ |(m:ℝ)*a-k| ≤ 1 / ((N:ℝ)+1) := by
  obtain ⟨k,m,hm,hmN,h⟩ := Real.exists_int_int_abs_mul_sub_le a hn
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
  have ha0 : 0 < a := lt_trans (by positivity) hl
  have hk0 : (0:ℝ) < (k:ℝ) := by
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hm1 ha0.le]
  have hk : 0 < k := by exact_mod_cast hk0
  have hkm : k ≤ m := by
    by_contra! he
    have h1 : (m:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show m+1 ≤ k by omega)
    linarith [(abs_le.mp h).1,mul_lt_mul_of_pos_left hlt (show (0:ℝ) < m by linarith)]
  refine ⟨m.toNat,k.toNat,by omega,by omega,by omega,?_⟩
  have hmc : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm.le
  have hkc : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  rw [hmc,hkc]
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr ((ha.intCast_mul hm.ne').ne_int k)),h⟩

theorem pi_bound (N : ℕ) (hN : 3 ≤ N) :
    ∃ m k : ℕ, 1 ≤ k ∧ k ≤ m ∧ m ≤ N ∧
      0 < |(m:ℝ)/π-k| ∧ |(m:ℝ)/π-k| ≤ 1 / ((N:ℝ)+1) := by
  have hp : π < (N:ℝ)+1 := by
    have h : (3:ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.pi_lt_four]
  have h0 : π⁻¹ < 1 := by
    rw [← one_div,div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hu : 1/((N:ℝ)+1) < π⁻¹ := by
    rw [← one_div π]
    exact one_div_lt_one_div_of_lt Real.pi_pos hp
  simpa only [div_eq_mul_inv] using bounded irrational_pi.inv h0 (by omega : 0 < N) hu

theorem gap {ε : ℝ} (he : 0 < ε) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ 0 < |(m:ℝ)/π-k| ∧ |(m:ℝ)/π-k| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  obtain ⟨m,k,hk,hkm,_,hp,hu⟩ := pi_bound (n+3) (by omega)
  refine ⟨m,k,by omega,by omega,hp,hu.trans_lt ?_⟩
  exact lt_trans (one_div_lt_one_div_of_lt (by positivity : 0 < (n:ℝ)+1)
    (by push_cast; linarith)) hn

#print axioms bounded
#print axioms pi_bound
#print axioms gap
end PrimeOrb.PowerGap31

