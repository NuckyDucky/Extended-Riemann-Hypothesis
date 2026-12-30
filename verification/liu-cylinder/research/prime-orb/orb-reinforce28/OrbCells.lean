import SuperZeta.CylinderWindowStability
import SuperZeta.PrimeCylinderMellin
import OrbGram

/-! Exact finite inversion of a weighted cylinder. Unscale each sample,
then telescope half-open dyadic intervals. The value at the upper endpoint
belongs to the cell, which fixes the strict inequality in the prefixSum. -/
noncomputable section
namespace PrimeOrb.Cylinder
open Real SuperZeta.CylinderWindowStability SuperZeta.PrimeCylinderMellin
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

def prefixSum (P : Finset ℕ) (b : ℕ → ℝ) (v : ℝ) : ℝ :=
  ∑ p ∈ P, if log (p:ℝ) < v then b p else 0

def collect (f : ℝ → ℝ) (N : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, exp ((v-j*log 2)/2) * f (v-j*log 2)

variable {P : Finset ℕ} (b : ℕ → ℝ) (pos : ∀ p ∈ P, 0 < p)
include pos

theorem step (v : ℝ) :
    exp (v/2) * score P b v = prefixSum P b v - prefixSum P b (v-log 2) := by
  rw [score,mul_left_comm,←exp_add,show v/2 + -(1/2:ℝ)*v = 0 by ring,exp_zero,mul_one,
    Finset.sum_filter,prefixSum,prefixSum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : 0 < (p:ℝ) := by exact_mod_cast pos p hp
  rw [support,Set.mem_Ioc,log_mul (by norm_num) h.ne']
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  split_ifs <;> grind

theorem telescope (N : ℕ) (v : ℝ) :
    collect (score P b) N v = prefixSum P b v - prefixSum P b (v-N*log 2) := by
  let f (j : ℕ) := prefixSum P b (v-j*log 2)
  have h (j : ℕ) : exp ((v-j*log 2)/2) * score P b (v-j*log 2) = f j - f (j+1) := by
    rw [step b pos]
    dsimp [f]
    push_cast
    rw [show v-j*log 2-log 2 = v-((j:ℝ)+1)*log 2 by ring]
  simp only [collect,h,Finset.sum_range_sub',f,Nat.cast_zero,zero_mul,sub_zero]

theorem recover {N : ℕ} {v : ℝ} (depth : v ≤ N * log 2) :
    collect (score P b) N v = prefixSum P b v := by
  rw [telescope b pos]
  suffices prefixSum P b (v-N*log 2) = 0 by rw [this,sub_zero]
  refine Finset.sum_eq_zero fun p hp => ite_eq_right ?_
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast pos p hp
  exact not_lt.mpr ((sub_nonpos.mpr depth).trans (log_nonneg h))

def read (f : ℝ → ℝ) (N p : ℕ) :=
  collect f N (log ((p:ℝ)+1)) - collect f N (log p)

theorem coefficient {N p : ℕ} (hp : p ∈ P) (depth : log ((p:ℝ)+1) ≤ N * log 2) :
    read (score P b) N p = b p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast pos p hp
  have hv := (log_le_log h (le_add_of_nonneg_right (zero_le_one' ℝ))).trans depth
  rw [read,recover b pos depth,recover b pos hv,prefixSum,prefixSum,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [ite_eq_left (log_lt_log h (lt_add_one _)),ite_eq_right (lt_irrefl _),sub_zero]
  intro q hq ne
  have ht : 0 < (q:ℝ) := by exact_mod_cast pos q hq
  simp only [log_lt_log_iff ht (show 0 < (p:ℝ) + 1 by positivity),log_lt_log_iff ht h]
  rcases lt_or_gt_of_ne ne with e|e
  · have a : (q:ℝ) < (p:ℝ) := by exact_mod_cast e
    rw [ite_eq_left (a.trans (lt_add_one _)),ite_eq_left a,sub_self]
  · have a : (p:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast Nat.succ_le_of_lt e
    rw [ite_eq_right (not_lt.mpr a),ite_eq_right (not_lt.mpr ((lt_add_one _).le.trans a)),sub_self]

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem compression (c : ℕ → ℝ) (cells : ℕ → E →ₗ[ℂ] V)
    (N : ℕ) (depth : ∀ p ∈ P, log ((p:ℝ)+1) ≤ N * log 2) :
    (∑ p ∈ P, (read (score P (fun p => c p * log p)) N p / √(p:ℝ)) • cells p) =
      Window.first P c cells := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [coefficient _ pos hp (depth p hp)]

omit pos in
theorem factor_ne (T : ℝ) :
    ((1-(2:ℂ)^(-(spectral T)))/spectral T) ≠ 0 := by
  have hs : spectral T ≠ 0 := by
    intro e
    have t := congrArg Complex.re e
    norm_num [spectral] at t
  refine div_ne_zero (sub_ne_zero.mpr ?_) hs
  have small : ‖(2:ℂ)^(-(spectral T))‖ < 1 := by
    have eq := Complex.norm_natCast_cpow_of_pos (show 0 < (2:ℕ) by decide) (-(spectral T))
    push_cast at eq
    rw [eq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [spectral])
  intro e
  rw [←e,norm_one] at small
  exact lt_irrefl _ small

theorem recover_mellin (T : ℝ) :
    (∑ p ∈ P, cell (b p) (log p) (log (2*(p:ℝ))) T) /
      ((1-(2:ℂ)^(-(spectral T)))/spectral T) =
      ∑ p ∈ P, (b p:ℂ)*(p:ℂ)^(-(spectral T)) := by
  have e := finite_prime_transform P b (fun p => (p:ℝ))
    (fun p hp => by exact_mod_cast pos p hp) T
  push_cast at e
  rw [e,mul_div_cancel_left₀ _ (factor_ne T)]

#print axioms telescope
#print axioms coefficient
#print axioms compression
#print axioms factor_ne
#print axioms recover_mellin
end PrimeOrb.Cylinder
