import RecoveryMatrix
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Limits of rows applied to inexact values

The input sequence may consist of any measurements with the indicated
eventual accuracy. One matrix row extracts one coefficient. Its proof
uses absolute convergence at 2 to bound all later Taylor terms at once.
-/
noncomputable section
namespace FieldTarget.Recovery
open Filter Topology
open Prefix (x rate)

def taylor (H : ℂ → ℂ) (j : ℕ) := (j.factorial : ℂ)⁻¹ * iteratedDeriv j H 1

def Accurate (H : ℂ → ℂ) (u : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ‖H (x n) - u n‖ ≤ C * rate n

variable {H : ℂ → ℂ} {u : ℕ → ℂ}

theorem expansion (h : Differentiable ℂ H) (z : ℂ) :
    HasSum (fun j => taylor H j * (z-1)^j) (H z) := by
  convert Complex.hasSum_taylorSeries_of_entire h 1 z using 1
  funext j
  simp only [taylor,smul_eq_mul]
  ring

theorem summable_taylor (h : Differentiable ℂ H) :
    Summable (fun j => ‖taylor H j‖) := by
  simpa only [show (2:ℂ)-1=1 by norm_num,one_pow,mul_one] using (expansion h 2).summable.norm

def mass (H : ℂ → ℂ) := ∑' j, ‖taylor H j‖

theorem remainder (h : Differentiable ℂ H) (k : ℕ) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    ‖H (x m) - sectionSum (taylor H) k m‖ ≤ (n:ℝ)⁻¹ ^ (k+1) * mass H := by
  let f := fun j => taylor H j * (x m-1)^j
  have hs : HasSum f (H (x m)) := expansion h _
  have he : H (x m) = sectionSum (taylor H) k m + ∑' j, f (j + (k+1)) :=
    hs.tsum_eq.symm.trans (hs.summable.sum_add_tsum_nat_add (k+1)).symm
  have hi : Function.Injective (fun j : ℕ => j + (k+1)) :=
    fun _ _ he => Nat.add_right_cancel he
  have ht := (hs.summable.comp_injective hi).norm
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [he,add_sub_cancel_left,mass,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ht).trans (Summable.tsum_le_tsum_of_inj
    (fun j => j + (k+1)) hi (fun j _ => by positivity) ?_ ht ((summable_taylor h).mul_left _))
  intro j
  dsimp [f]
  rw [norm_mul,norm_pow,Prefix.distance,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)⁻¹)
    (inv_anti₀ hp (by exact_mod_cast hm)) _).trans ?_
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hv) (Nat.le_add_left _ _)

theorem residual (h : Differentiable ℂ H) (a : Accurate H u) (k : ℕ) (i : Fin (k+1)) :
    Tendsto (fun n : ℕ => (n:ℂ)^k * (u (i.val.succ*n) -
      sectionSum (taylor H) k (i.val.succ*n))) atTop (𝓝 0) := by
  obtain ⟨C,hC,good⟩ := a
  have late : Tendsto (fun n : ℕ => i.val.succ*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n i.val.succ_pos) tendsto_id
  have zero : Tendsto (fun n : ℕ => C * ((n:ℝ)^k * rate n) + (n:ℝ)⁻¹ * mass H)
      atTop (𝓝 0) := by
    have small : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [rate,mul_zero,zero_mul,add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one k
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C).add (small.mul_const (mass H))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ zero
  filter_upwards [eventually_gt_atTop 0,late.eventually good] with n hn hn'
  let m := i.val.succ*n
  have hm : n ≤ m := Nat.le_mul_of_pos_left n i.val.succ_pos
  have hg : ‖u m - H (x m)‖ ≤ C * rate n := by
    rw [norm_sub_rev]
    exact hn'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm) hC)
  have hb := (norm_sub_le_norm_sub_add_norm_sub (u m) (H (x m))
    (sectionSum (taylor H) k m)).trans (add_le_add hg (remainder h k hn hm))
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)^k)).trans_eq ?_
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_add,pow_succ (n:ℝ)⁻¹,inv_pow,← mul_assoc _ _ (mass H),
    ← mul_assoc _ _ (n:ℝ)⁻¹,mul_inv_cancel₀ (pow_ne_zero k hn'),one_mul,mul_left_comm]

theorem convergence (h : Differentiable ℂ H) (a : Accurate H u) (k : ℕ) :
    Tendsto (fun n => extract k n u) atTop (𝓝 (taylor H k)) := by
  have hlim := tendsto_finsetSum Finset.univ
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k+1)))) =>
      (residual h a k i).const_mul ((table k)⁻¹ (Fin.last k) i))
  simp only [mul_zero,Finset.sum_const_zero] at hlim
  have step : Tendsto (fun n => extract k n u - taylor H k) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn using (difference (taylor H) u k n hn).symm
  simpa only [sub_add_cancel,zero_add] using step.add_const (taylor H k)

end FieldTarget.Recovery
end

#print axioms FieldTarget.Recovery.expansion
#print axioms FieldTarget.Recovery.summable_taylor
#print axioms FieldTarget.Recovery.remainder
#print axioms FieldTarget.Recovery.residual
#print axioms FieldTarget.Recovery.convergence
