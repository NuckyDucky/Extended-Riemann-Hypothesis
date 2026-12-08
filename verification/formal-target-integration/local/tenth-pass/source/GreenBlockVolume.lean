import PrimeHornAllRanks
import SexticRootWindow
import PrimeHornMarkerQuadrature
import SexticRootWindowAnalyticBridge
import CompactDirichletFieldLink

/-! On the actual green partition keep the exact quaternion join and the
smaller volumes inside the long gaps. All remaining local volumes, together,
are below every positive power of the starting cutoff on fixed-width windows. -/
namespace PrimeHorn.GreenBlockVolume
noncomputable section
open FieldTarget Finset MeasureTheory Filter
open SuperZetaResearch.LiuComparison
open ArtinPrimitiveRootsConjecture
open private blockDriftBound_le_of_sqrt_mesh from PrimeHornMarkerQuadrature
open scoped Classical

def shortGap (a b : ℝ) : Prop :=
  ((⌈Real.exp b⌉₊ - ⌈Real.exp a⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (a/2)

def localMin (a b : ℝ) := min (posBlock a b) (negBlock a b)

private theorem local_nonneg (a b : ℝ) : 0 ≤ localMin a b := by
  have hn : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  unfold localMin posBlock negBlock
  rw [signed_disk_volume_eq sextic_reading_measurable, signed_disk_volume_eq hn]
  exact le_min (integral_nonneg fun _ => le_max_right _ _)
    (integral_nonneg fun _ => le_max_right _ _)

def shortSum (t : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ range m, if shortGap (t j) (t (j+1)) then localMin (t j) (t (j+1)) else 0

def longSum (t : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ range m, if shortGap (t j) (t (j+1)) then 0 else localMin (t j) (t (j+1))

theorem short_sum_bound (P : PlaceChoices) (t : ℕ → ℝ) (m : ℕ)
    (ht : Monotone t) (ha : 0 ≤ t 0) :
    0 ≤ shortSum t m ∧ shortSum t m ≤ 4*t m*(t m-t 0) := by
  have htel (k : ℕ) : ∑ j ∈ range k, (t (j+1)-t j) = t k-t 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  constructor
  · apply sum_nonneg
    intro j _
    split_ifs <;> first | exact local_nonneg .. | exact le_rfl
  · calc
      shortSum t m ≤ ∑ j ∈ range m, 4*t m*(t (j+1)-t j) := by
        apply sum_le_sum
        intro j hj
        have hj0 := ha.trans (ht (Nat.zero_le j))
        have hstep := ht j.le_succ
        have hlast := ht (mem_range.mp hj)
        split_ifs with hs
        · exact ((smaller_volume_le_single_gap P hj0 hstep).trans
            (blockDriftBound_le_of_sqrt_mesh hj0 hstep hs)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hstep))
        · exact mul_nonneg (mul_nonneg (by norm_num) (ha.trans (ht (Nat.zero_le m))))
            (sub_nonneg.mpr hstep)
      _ = _ := by rw [← mul_sum, htel]

/-- Quaternion net increments for all blocks are kept, even on a short block. -/
def longAndJoin (P : PlaceChoices) (a b : ℝ) : ℝ :=
  let N := ⌊Real.exp b⌋₊+1
  let t := AllRanks.cut P a b N
  longSum t (N+1) + joinCost (range (N+1))
    (fun j => paintedBlockNet (paintedPath (sexticStep P)) N (t j) (t (j+1)))

theorem actual_green_remainder (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ AllRanks.area P a b - longAndJoin P a b ∧
    AllRanks.area P a b - longAndJoin P a b ≤ 4*b*(b-a) := by
  let N := ⌊Real.exp b⌋₊+1
  let t := AllRanks.cut P a b N
  have hm := AllRanks.cut_mono P hab N
  have he : t (N+1) = b := by simp [t, AllRanks.cut]
  have hs : t 0 = a := rfl
  have hsplit : (∑ j ∈ range (N+1), localMin (t j) (t (j+1))) =
      shortSum t (N+1) + longSum t (N+1) := by
    rw [shortSum, longSum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hid : AllRanks.area P a b - longAndJoin P a b = shortSum t (N+1) := by
    unfold AllRanks.area longAndJoin
    dsimp only
    change (∑ j ∈ range (N+1), localMin (t j) (t (j+1))) + _ - (longSum t (N+1) + _) = _
    rw [hsplit]
    ring
  rw [hid]
  simpa only [he,hs] using short_sum_bound P t (N+1) hm (hs.symm ▸ ha)

private theorem poly_bound (δ κ : ℝ) (hk : 0 < κ) :
    ∀ᶠ U : ℝ in atTop, 4*((1+δ)*U)*((1+δ)*U-U) ≤ Real.exp (κ*U) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 hk).const_mul_left (4*(1+δ)*δ)
  filter_upwards [h.bound (by norm_num : (0:ℝ)<1)] with U hU
  have hle := (le_abs_self ((4*(1+δ)*δ)*U^2)).trans
    (by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hU :
      |(4*(1+δ)*δ)*U^2| ≤ Real.exp (κ*U))
  linarith only [show 4*((1+δ)*U)*((1+δ)*U-U) = (4*(1+δ)*δ)*U^2 by ring, hle]

theorem actual_short_part_below_every_power (P : PlaceChoices) {δ κ : ℝ}
    (hd : 0 < δ) (hk : 0 < κ) : ∀ᶠ U : ℝ in atTop,
    AllRanks.area P U ((1+δ)*U) - longAndJoin P U ((1+δ)*U) ≤ Real.exp (κ*U) := by
  filter_upwards [poly_bound δ κ hk, eventually_ge_atTop (0:ℝ)] with U h hU
  exact (actual_green_remainder P hU (by nlinarith [mul_nonneg hd.le hU])).2.trans h

def CofinalLongAndJoin (P : PlaceChoices) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    longAndJoin P U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem cofinal_long_and_join_iff (P : PlaceChoices) :
    CofinalLongAndJoin P ↔ CofinalSexticVolumes := by
  rw [← AllRanks.cofinal_green_rank_area_iff P]
  constructor
  · intro h κ hk hk'
    have hk2 : 0 < κ/2 := by linarith
    obtain ⟨δ,hd,good⟩ := h (κ/2) hk2 (by linarith)
    obtain ⟨start,hs⟩ := eventually_atTop.1 (actual_short_part_below_every_power P hd hk2)
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hu,hsmall⟩ := good (max (max t start) (1/(κ/2)))
    have low := (le_max_left (max t start) _).trans hu
    have err := hs U ((le_max_right t start).trans low)
    have big : 1 ≤ κ/2*U := by
      simpa [mul_comm] using (div_le_iff₀ hk2).mp ((le_max_right (max t start) _).trans hu)
    have two : 2 ≤ Real.exp (κ/2*U) := by linarith [Real.add_one_le_exp (κ/2*U)]
    refine ⟨U,(le_max_left t start).trans low,?_⟩
    calc _ ≤ 2*Real.exp (κ/2*U) := by linarith
         _ ≤ Real.exp (κ/2*U)*Real.exp (κ/2*U) :=
           mul_le_mul_of_nonneg_right two (Real.exp_pos _).le
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · intro h κ hk hk'
    obtain ⟨δ,hd,good⟩ := h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hu,small⟩ := good (max t 0)
    have hU := (le_max_right t 0).trans hu
    have nonneg := (actual_green_remainder P (b := (1+δ)*U) hU (by nlinarith [mul_nonneg hd.le hU])).1
    exact ⟨U,(le_max_left t 0).trans hu,by linarith⟩

theorem zero_forces_long_or_join (P : PlaceChoices)
    (hoff : ¬ DedekindZetaRH Discriminant23GaloisField) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > 0, ∃ t : ℝ, ∀ U ≥ t,
      Real.exp (κ*U) < longAndJoin P U ((1+δ)*U) := by
  classical
  have h : ¬ CofinalLongAndJoin P := fun b => hoff
    (sextic_rh_of_cofinal_volumes ((compactDirichlet_premise_eq ▸
      publishedDirichletOnFieldPin) 23) ((cofinal_long_and_join_iff P).mp b))
  unfold CofinalLongAndJoin at h
  push Not at h
  exact h

end
end PrimeHorn.GreenBlockVolume

#print axioms PrimeHorn.GreenBlockVolume.short_sum_bound
#print axioms PrimeHorn.GreenBlockVolume.actual_green_remainder
#print axioms PrimeHorn.GreenBlockVolume.actual_short_part_below_every_power
#print axioms PrimeHorn.GreenBlockVolume.cofinal_long_and_join_iff
#print axioms PrimeHorn.GreenBlockVolume.zero_forces_long_or_join
