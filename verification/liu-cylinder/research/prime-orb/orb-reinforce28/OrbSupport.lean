import OrbUniform
import OrbAggregate

/-! Uniform estimates for translated period subprobabilities. -/
noncomputable section
namespace PrimeOrb.LipschitzTest
open Filter Real Finset MeasureTheory NumberField
open OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open OrbArithmetic.Common

def frame (b m : ℕ) := lower (right b m) \ lower (left b m)
def part (b m : ℕ) (s : ℝ) (W : ℝ → ℝ) (p : Nat.Primes) :=
  if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
    W (log p.val - log (Xval b m) + log s)
  else 0

variable {b m : ℕ} {s L : ℝ} {W : ℝ → ℝ}
    {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

theorem inside (hb : 1 < b) (hm : 0 < m) (hs : s ∈ Set.Icc (1 / (b:ℝ)) b)
    (p : Nat.Primes) (h : |log p.val - log (Xval b m) + log s| ≤ log b / 2) :
    p ∈ frame b m := by
  have bp : 0 < (b:ℝ) := by positivity
  have mp : 0 < (m:ℝ) := by positivity
  have h1 := log_pos (show (1:ℝ) < b by exact_mod_cast hb)
  have lo := log_le_log (show 0 < 1 / (b:ℝ) by positivity) hs.1
  rw [one_div,log_inv] at lo
  have hi := log_le_log ((show 0 < 1 / (b:ℝ) by positivity).trans_le hs.1) hs.2
  have x : log (Xval b m) = 2*log m + 100*log b := by
    rw [Xval,log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
  rw [abs_le,x] at h
  rw [frame,Finset.mem_sdiff,mem_lower,mem_lower,not_lt,loc,right,left]
  constructor <;> linarith only [h.1,h.2,h1,lo,hi]

theorem past (hb : 1 < b) (hm : 0 < m) (p : Nat.Primes) (hp : p ∈ frame b m) :
    b ≤ p.val := by
  rw [frame,Finset.mem_sdiff,mem_lower,mem_lower,not_lt,loc,left] at hp
  have bp : (1:ℝ) ≤ b := by exact_mod_cast hb.le
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have z : log b ≤ log p.val := by linarith only [hp.2,log_nonneg bp,log_nonneg mp]
  have z' := (log_le_log_iff (zero_lt_one.trans_le bp) (ppos p)).mp z
  exact_mod_cast z'

theorem finite (hb : 1 < b) (hm : 0 < m) (hs : s ∈ Set.Icc (1 / (b:ℝ)) b)
    (w : Weight) (W : ℝ → ℝ) :
    (∑' p, w p * part b m s W p) = ∑ p ∈ frame b m, w p * part b m s W p := by
  apply tsum_eq_sum
  intro p hp
  unfold part
  rw [ite_eq_right (fun e => hp (inside hb hm hs p e)),mul_zero]

lemma single (hb : 1 < b) (m : ℕ) (test : Test L W) (g : Gal(K/ℚ)) (s : ℝ) :
    (∑ p ∈ frame b m, primeWeight g p * part b m s W p) ≤
    cut (reweighted (ordinary g) (fun u => W (u+(-log (Xval b m)+log s)))) (right b m) -
      cut (reweighted (ordinary g) (fun u => W (u+(-log (Xval b m)+log s)))) (left b m) := by
  have xy : left b m ≤ right b m := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb.le)))
  have sub : lower (left b m) ⊆ lower (right b m) :=
    fun p hp => mem_lower.mpr ((mem_lower.mp hp).trans_le xy)
  rw [cut,cut,← sum_sdiff_eq_sub sub]
  refine sum_le_sum fun p _ => ?_
  rw [reweighted,loc,← add_assoc,← sub_eq_add_neg]
  unfold part
  split
  · exact mul_le_mul_of_nonneg_right (ordinary_ge g p) (test.pos _)
  · rw [mul_zero]
    exact mul_nonneg (ordinary_nonneg g p) (test.pos _)

variable [IsGalois ℚ K]

theorem convex (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (J : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ (L : ℝ), 0 < L → ∀ (W : ℝ → ℝ), Test L W →
      ∀ s : ℝ, ∀ (ι : Type) [Fintype ι] (g : ι → Gal(K/ℚ)) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
      (∑ p ∈ frame b (b^J), OrbArithmetic.Common.blend g a p * part b (b^J) s W p) ≤
        L / Module.finrank ℚ K + slack b (b^J) := by
  filter_upwards [uniform K J,eventually_gt_atTop 1] with b step hb L hl W test s ι _ g a pos one
  let F := part b (b^J) s W
  let R : ℝ := L / Module.finrank ℚ K + slack b (b^J)
  calc
    _ = ∑ i, a i * ∑ p ∈ frame b (b^J), primeWeight (g i) p * F p := by
      simp only [OrbArithmetic.Common.blend,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, a i * R := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pos i)
      exact (single hb (b^J) test (g i) s).trans
        (step L hl _ (test.shift _) (g i))
    _ = _ := by rw [← Finset.sum_mul,one,one_mul]

#print axioms inside
#print axioms past
#print axioms finite
#print axioms single
#print axioms convex
end PrimeOrb.LipschitzTest
