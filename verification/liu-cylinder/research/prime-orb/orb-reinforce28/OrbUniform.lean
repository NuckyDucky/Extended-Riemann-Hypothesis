import OrbPeriod
import RayResult
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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


def left (b m : ℕ) := 2*log m + 98*log b
def right (b m : ℕ) := left b m + 4*log b
def slack (b m : ℕ) : ℝ := 1 / ((m:ℝ) * b^48)

lemma log_room (D : ℕ) (A : ℝ) :
    ∀ᶠ b : ℕ in atTop, A * (log b)^D ≤ b := by
  have little := (isLittleO_log_rpow_rpow_atTop (D:ℝ) (show (0:ℝ) < 1 by norm_num)).const_mul_left A
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (little.bound one_pos)] with b hb
  simp only [rpow_natCast,rpow_one,one_mul,Real.norm_eq_abs,Nat.abs_cast] at hb
  exact (le_abs_self _).trans hb

theorem room (J M : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ b : ℕ in atTop, beginAt M ≤ left b (b^J) ∧
      B * loss M (left b (b^J)) * (1 + (right b (b^J) - left b (b^J))) ≤ slack b (b^J) := by
  let D : ℝ := 2*(J:ℝ) + 98
  have late : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [late.eventually (eventually_ge_atTop (beginAt M)),eventually_gt_atTop 1,
    log_room (M+1) (5*B*D^M)] with b high large fee
  have hb : (1:ℝ) < b := by exact_mod_cast large
  have bp := zero_lt_one.trans hb
  have big : 1 ≤ log b := (beginAt_one M).trans high
  have non : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have e : left b (b^J) = D * log b := by
    rw [left,Nat.cast_pow,log_pow]
    dsimp [D]
    ring
  have start : beginAt M ≤ left b (b^J) := by
    rw [e]
    exact high.trans (le_mul_of_one_le_left (zero_le_one.trans big)
      (by unfold D; linarith only [non]))
  have hm : 0 < ((b^J:ℕ):ℝ) := by positivity
  have mid : floorScale (left b (b^J)) = ((b^J:ℕ):ℝ) * b^49 := by
    rw [floorScale,left,show (2*log ((b^J:ℕ):ℝ) + 98*log b)/2 =
      log ((b^J:ℕ):ℝ) + 49*log b by ring,exp_add,exp_log hm,
      ← show log ((b:ℝ)^49) = 49*log b by rw [log_pow]; norm_num,
      exp_log (by positivity)]
  have main : B * left b (b^J)^M * (1 + (right b (b^J) - left b (b^J))) ≤ b := by
    rw [right,add_sub_cancel_left,e,mul_pow]
    have b0 : 0 ≤ B := zero_le_one.trans hB
    have d0 : 0 < D := by unfold D; positivity
    have l0 : 0 < log b := zero_lt_one.trans_le big
    refine (mul_le_mul_of_nonneg_left (show 1 + 4*log b ≤ 5 * log b by linarith only [big])
      (show 0 ≤ B * (D^M * (log b)^M) by positivity)).trans ?_
    rw [pow_succ] at fee
    convert fee using 1
    ring
  refine ⟨start,?_⟩
  rw [loss,mid,← mul_div_assoc,div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right main (by positivity)).trans_eq ?_
  rw [slack]
  field_simp

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem uniform (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (J : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ (L : ℝ), 0 < L → ∀ (W : ℝ → ℝ), Test L W →
      ∀ g : Gal(K/ℚ),
      cut (reweighted (ordinary g) W) (right b (b^J)) -
        cut (reweighted (ordinary g) W) (left b (b^J)) ≤
      L / Module.finrank ℚ K + slack b (b^J) := by
  obtain ⟨M,B,_,hB,cap⟩ := all_intervals K
  filter_upwards [room J M hB,eventually_ge_atTop 1] with b h hb L hl W test g
  let x := left b (b^J)
  let y := right b (b^J)
  have xy : x ≤ y := le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)))
  have step (u : ℝ) (hu : u ∈ Set.Icc x y) :
      |cut (ordinary g) y - cut (ordinary g) u - (y-u)/Module.finrank ℚ K| ≤ B * loss M x :=
    (cap u (h.1.trans hu.1) y hu.2 g).trans
      (mul_le_mul_of_nonneg_left (loss_mono h.1 hu.1) (zero_le_one.trans hB))
  have e := (le_abs_self _).trans
    ((error test.lip xy _ _ _ (test.at_most x) step).trans h.2)
  have m := div_le_div_of_nonneg_right (test.mass xy hl)
    (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ Module.finrank ℚ K)
  exact (sub_le_iff_le_add'.mp e).trans (add_le_add_left m _)

#print axioms room
#print axioms uniform
end PrimeOrb.LipschitzTest
