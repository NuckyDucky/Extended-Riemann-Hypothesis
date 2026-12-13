import TertiaryScale

/-! In a sharp shell, most of Liu's log weight sees the entire count.
Only the log-width of the shell itself is charged at the reverse maximum.
No upper bound on the count or the maximum is assumed beyond the stated
finite, pointwise comparison. -/
namespace FieldTarget.PrimePairs.TertiaryCounts
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset LiuStepFive
open TertiaryWindow TertiaryBridge TertiaryLiu TertiaryScale
open scoped Classical
noncomputable section

def start (m : ℕ) := m/2+1

theorem head_le {m : ℕ} (h : 2 ≤ m) : start m ≤ m := by unfold start; omega

theorem log_tail (m : ℕ) (hm : 2 ≤ m) :
    Real.log m - Real.log (start m) ≤ Real.log 2 := by
  have h : 0 < (start m : ℝ) := by unfold start; positivity
  have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < m) : (0:ℝ) < m)
    (show (m:ℝ) ≤ 2 * (start m:ℝ) by exact_mod_cast (show m ≤ 2 * start m by unfold start; omega))
  rw [Real.log_mul (by norm_num) h.ne'] at hl
  linarith

theorem head_fraction (m : ℕ) (hm : 13322851466 ≤ m) :
    (97/100:ℝ)*Real.log m ≤ Real.log (start m) := by
  have h : (2:ℝ)^100 ≤ (m:ℝ)^3 := by
    calc
      _ ≤ (13322851466:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) _
  have q := Real.log_le_log (by positivity : (0:ℝ)< 2^100) h
  rw [Real.log_pow,Real.log_pow] at q
  push_cast at q
  linarith only [log_tail m (by omega), q]

theorem sum_bound (m : ℕ) (hm : 2 ≤ m) (d : ℕ → ℝ) (c r : ℝ)
    (hc : ∀ k < start m, d k = c) (hr : ∀ k < m, d k ≤ r) :
    (∑ k ∈ range m, step k * d k) ≤
      Real.log m * c + (Real.log m - Real.log (start m)) * (r-c) := by
  let A := range (start m)
  let B := range m
  have sub : A ⊆ B := range_mono (head_le hm)
  have first : ∑ k ∈ A, step k * d k = Real.log (start m) * c := by
    rw [← step_sum, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [hc k (mem_range.mp hk)]
  have rest : (∑ k ∈ B \ A, step k * d k) ≤ (Real.log m - Real.log (start m))*r := by
    rw [← step_sum, ← step_sum, ←sum_sdiff_eq_sub sub,sum_mul]
    refine sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hr k (mem_range.mp (mem_sdiff.mp hk).1)) (step_nonneg k)
  rw [sum_sdiff_eq_sub sub,first] at rest
  change (∑ k ∈ B, step k * d k) ≤ _
  linarith only [rest]

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem unchanged (m k : ℕ) (hk : k < start m) :
    splitCellSuffixCount K m k = splitCellSuffixCount K m 0 := by
  unfold splitCellSuffixCount
  congr 1
  ext p
  simp only [mem_filter,cellIndices,mem_range]
  unfold start at hk
  grind

theorem initial (m k : ℕ) (hk : k < start m) :
    discrepancy K L m k = discrepancy K L m 0 := by
  rw [discrepancy,unchanged K _ _ hk,unchanged L _ _ hk,discrepancy]

theorem premium (m : ℕ) (hm : 2 ≤ m) (r : ℝ)
    (hr : ∀ k < m, discrepancy K L m k ≤ r) :
    score (weight K L) m ≤ Real.log m * discrepancy K L m 0 +
      Real.log 2 * (r - discrepancy K L m 0) := by
  rw [← tauCell_eq, tauCell_eq_liu]
  have he := sum_bound m hm (discrepancy K L m) (discrepancy K L m 0) r
    (initial K L m) hr
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (log_tail m hm) (sub_nonneg.mpr (hr 0 (by omega)))))

def twoGroups (t : ℝ) (m : ℕ) (r : ℝ) :=
  97/100 * Real.exp (t*Real.log m*discrepancy K L m 0) +
  3/100 * Real.exp (t*Real.log m*r)

theorem grouped (m : ℕ) (hm : 13322851466 ≤ m) (t r : ℝ) (ht : 0 ≤ t)
    (hr : ∀ k < m, discrepancy K L m k ≤ r) :
    suffixMean K L t m ≤ twoGroups K L t m r := by
  let f := fun x : ℝ => Real.exp (t*Real.log m*x)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have mono : Monotone f := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h (mul_nonneg ht hl.le))
  have h := sum_bound m (by omega) (fun k => f (discrepancy K L m k))
    (f (discrepancy K L m 0)) (f r) (fun k hk => congrArg f (initial K L m k hk))
    (fun k hk => mono (hr k hk))
  rw [suffixMean, ite_eq_left (by omega : 2 ≤ m),div_le_iff₀ hl]
  refine h.trans ?_
  have hx := mul_le_mul_of_nonneg_right (head_fraction m hm)
    (sub_nonneg.mpr (mono (hr 0 (by omega))))
  change _ ≤ (97/100*f (discrepancy K L m 0) + 3/100*f r)*Real.log m
  linarith only [hx]

theorem grouped_area {U V s b : ℝ} (r : ℕ → ℝ)
    (hu : 0 ≤ U) (hv : U ≤ V) (hs : 0 < s)
    (hm : ∀ m ∈ cells U V, 13322851466 ≤ m)
    (hr : ∀ m ∈ cells U V, ∀ k < m, discrepancy K L m k ≤ r m)
    (hz : moment U V (fun m => twoGroups K L (tilt s U V m) m (r m)) ≤ (V-U)*Real.exp b) :
    s * positiveAreaCellSum (score (weight K L)) (1/2) U V ≤ (V-U)*b := by
  apply area_by_suffix K L hs hu hv
  refine le_trans ?_ hz
  refine sum_le_sum fun m h => mul_le_mul_of_nonneg_left ?_ (clip_bounds hu h).2.2.2
  exact max_le_max le_rfl (grouped K L m (hm m h) _ _ (mul_nonneg hs.le (Real.exp_pos _).le) (hr m h))

theorem numerical_separation {M D W : ℝ}
    (hM : M ≤ 71850300339995171221 / 10^22)
    (hD : 75408308679554474438 / 10^22 ≤ D)
    (lo : 73289531772354339707 / 10^22 ≤ W)
    (hi : W ≤ 73289533020722492964 / 10^22) :
    M < 980363/1000000*W ∧ 1028909/1000000*W < D := by
  constructor <;> linarith only [hM,hD,lo,hi]

end
end FieldTarget.PrimePairs.TertiaryCounts

#print axioms FieldTarget.PrimePairs.TertiaryCounts.head_le
#print axioms FieldTarget.PrimePairs.TertiaryCounts.log_tail
#print axioms FieldTarget.PrimePairs.TertiaryCounts.head_fraction
#print axioms FieldTarget.PrimePairs.TertiaryCounts.sum_bound
#print axioms FieldTarget.PrimePairs.TertiaryCounts.unchanged
#print axioms FieldTarget.PrimePairs.TertiaryCounts.initial
#print axioms FieldTarget.PrimePairs.TertiaryCounts.premium
#print axioms FieldTarget.PrimePairs.TertiaryCounts.grouped
#print axioms FieldTarget.PrimePairs.TertiaryCounts.grouped_area
#print axioms FieldTarget.PrimePairs.TertiaryCounts.numerical_separation
