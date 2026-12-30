import Mathlib.NumberTheory.LSeries.WeakPNT

/-! ## Counting primes in the upper multiplicative interval
Uses Mathlib's weak prime number theorem only. -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Asymptotics
open scoped Topology
set_option maxHeartbeats 650000

def primeTotal (x : ℝ) := Nat.primeCounting ⌊x⌋₊

theorem total_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (primeTotal (x/a):ℝ)/primeTotal x) atTop (𝓝 (1/a)) := by
  have pnt : Tendsto (fun x : ℝ => (primeTotal x:ℝ)/(x/log x)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one (u:=fun x : ℝ => (primeTotal x:ℝ))
      (v:=fun x : ℝ => x/log x) ?_).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (log_pos hx).ne'
  have dx : Tendsto (fun x : ℝ => x/a) atTop atTop := tendsto_id.atTop_div_const ha
  have ratio := (pnt.comp dx).div pnt (one_ne_zero' ℝ)
  have shift : Tendsto (fun x : ℝ => 1 + log a/log (x/a)) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp dx))
  have g := (ratio.mul shift).div_const a
  rw [div_one,add_zero,one_mul] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),dx.eventually (eventually_gt_atTop 1),
    pnt.eventually (Ioi_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with x hx hx' ht
  have xp := zero_lt_one.trans hx
  have lx := log_pos hx
  have ly := log_pos hx'
  have px : (primeTotal x:ℝ) ≠ 0 := by
    intro e
    change 0 < (primeTotal x:ℝ)/(x/log x) at ht
    rw [e,zero_div] at ht
    exact lt_irrefl _ ht
  change ((primeTotal (x/a):ℝ)/(x/a/log (x/a)) / ((primeTotal x:ℝ)/(x/log x))) *
    (1+log a/log (x/a))/a = _
  have eq : 1 + log a/log (x/a) = log x/log (x/a) := by
    rw [← div_self ly.ne',← add_div,log_div xp.ne' ha.ne',sub_add_cancel]
  rw [eq]
  field_simp

#print axioms total_ratio
end OrbArithmetic.Peak
