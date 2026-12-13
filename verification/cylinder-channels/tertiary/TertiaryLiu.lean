import TertiaryBridge

/-! A sufficient lifted bound using Liu integer suffix discrepancies. The
correct log weights are retained rather than taking the worst prefix.
The last two lemmas check the numerical comparison and the area inference
given the inputs supplied by the outside enumeration. -/
namespace FieldTarget.PrimePairs.TertiaryLiu
open DyadicPrimeWindow Finset LiuStepFive TertiaryBridge TertiaryWindow
open scoped Classical
noncomputable section

def step (k : ℕ) : ℝ := Real.log ((k+1:ℕ):ℝ) - Real.log k

theorem step_nonneg (k : ℕ) : 0 ≤ step k := by
  cases k with
  | zero => simp [step]
  | succ k =>
    apply sub_nonneg.mpr
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.le_succ (k+1))

theorem step_sum (m : ℕ) : ∑ k ∈ range m, step k = Real.log m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,step]; ring

theorem tangent_lower (x y : ℝ) : Real.exp x * (1 + (y-x)) ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x) = y by ring,add_comm (y-x)] at h
  exact h

theorem convex_exp (m : ℕ) (d : ℕ → ℝ) (t : ℝ) :
    Real.log m * Real.exp (t * ∑ k ∈ range m, step k * d k) ≤
    ∑ k ∈ range m, step k * Real.exp (t * Real.log m * d k) := by
  let x := t * ∑ k ∈ range m, step k * d k
  have equal : (∑ k ∈ range m, step k * (Real.exp x *
      (1 + (t * Real.log m * d k - x)))) = Real.log m * Real.exp x := by
    calc
      _ = ∑ k ∈ range m, ((Real.exp x*(1-x))*step k +
          (Real.exp x*t*Real.log m)*(step k*d k)) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [sum_add_distrib,←mul_sum,←mul_sum,step_sum]
        dsimp only [x]
        ring
  rw [← equal]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (tangent_lower _ _) (step_nonneg _)

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

def discrepancy (m k : ℕ) := (Module.finrank ℚ K : ℝ)*splitCellSuffixCount K m k -
  (Module.finrank ℚ L : ℝ)*splitCellSuffixCount L m k

def suffixMean (t : ℝ) (m : ℕ) :=
  if 2 ≤ m then (∑ k ∈ range m, step k * Real.exp (t*Real.log m*discrepancy K L m k)) /
    Real.log m else 1

theorem suffix_dominates (tag : ℕ → Bool) (t : ℝ) (m : ℕ) :
    readout tag (weight K L) t m ≤ suffixMean K L t m := by
  rw [tau_reading,tauCell_eq_liu]
  change Real.exp (t * ∑ k ∈ range m, step k * discrepancy K L m k) ≤ _
  rw [suffixMean]
  split
  next hm =>
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    rw [le_div_iff₀ hl,mul_comm]
    exact convex_exp _ _ _
  next hm =>
    have : m ≤ 1 := by omega
    interval_cases m <;> simp [step]

theorem moment_comparison (tag : ℕ → Bool) (s : ℝ) {U V : ℝ} (hu : 0 ≤ U) :
    moment U V (fun m => readout tag (weight K L) (tilt s U V m) m) ≤
      moment U V (fun m => suffixMean K L (tilt s U V m) m) := by
  exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (suffix_dominates K L tag _ _)) (clip_bounds hu hm).2.2.2

theorem area_by_suffix {s U V b : ℝ} (hs : 0 < s) (hu : 0 ≤ U) (hv : U ≤ V)
    (hz : moment U V (fun m => suffixMean K L (tilt s U V m) m) ≤ (V-U)*Real.exp b) :
    s * positiveAreaCellSum (score (weight K L)) (1/2) U V ≤ (V-U)*b :=
  readout_area (fun _ => false) _ hu hv hs
    ((moment_comparison K L _ s hu).trans hz)

theorem rational_enclosure {x : ℝ} (hx : x < 2) :
    x ≤ Real.exp (x-1) ∧ Real.exp (x-1) ≤ 1 / (2-x) := by
  constructor
  · linarith only [Real.add_one_le_exp (x-1)]
  · rw [le_div_iff₀ (show 0 < 2-x by linarith)]
    calc
      _ ≤ Real.exp (x-1) * Real.exp (1-x) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (1-x)])
          (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,show x-1+(1-x) = 0 by ring,Real.exp_zero]

theorem enclosure_input {M W : ℝ} (hi : M ≤ 70927241007740902467 / 10^22)
    (lo : 73289531772354339707 / 10^22 ≤ W) : M < (967768/1000000)*W ∧ M < W := by
  constructor <;> linarith only [hi,lo]

theorem rebound_area (a : ℕ → ℝ) (tag : ℕ → Bool) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V)
    (hi : moment U V (fun m => readout tag a (tilt (1/17) U V m) m) / Real.exp 1 ≤
       70927241007740902467 / 10^22)
    (lo : 73289531772354339707 / 10^22 ≤ V-U)
    (hw : V-U ≤ 73289533020722492964 / 10^22) :
    positiveAreaCellSum (score a) (1/2) U V < 124592207 / 1000000000 := by
  have h := (div_lt_iff₀ (Real.exp_pos 1)).mp (enclosure_input hi lo).2
  have ht := readout_area tag a hu hv (by norm_num : (0:ℝ) < 1/17) h.le
  linarith only [hw,ht]

end
end FieldTarget.PrimePairs.TertiaryLiu

#print axioms FieldTarget.PrimePairs.TertiaryLiu.step_nonneg
#print axioms FieldTarget.PrimePairs.TertiaryLiu.step_sum
#print axioms FieldTarget.PrimePairs.TertiaryLiu.tangent_lower
#print axioms FieldTarget.PrimePairs.TertiaryLiu.convex_exp
#print axioms FieldTarget.PrimePairs.TertiaryLiu.suffix_dominates
#print axioms FieldTarget.PrimePairs.TertiaryLiu.moment_comparison
#print axioms FieldTarget.PrimePairs.TertiaryLiu.area_by_suffix
#print axioms FieldTarget.PrimePairs.TertiaryLiu.rational_enclosure
#print axioms FieldTarget.PrimePairs.TertiaryLiu.enclosure_input
#print axioms FieldTarget.PrimePairs.TertiaryLiu.rebound_area
