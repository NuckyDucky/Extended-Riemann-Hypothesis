import PrimeHornRankArrivals

/-! Partition every log window at every actual green Frobenius step. -/
namespace PrimeHorn.AllRanks

open Finset FieldTarget MeasureTheory Set
open SuperZetaResearch.LiuComparison
open scoped Classical

noncomputable section

def greenStep (P : PlaceChoices) (p : ℕ) : Prop :=
  (p.Prime ∧ p ≠ 23) ∧ decodedPrimeTrace P p = 2

/-- Repeated cuts give zero-length intervals. The final step closes the right
endpoint even when it falls between two green primes. -/
def cut (P : PlaceChoices) (a b : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => a
  | n+1 => if N ≤ n then b else if greenStep P n then
      max (cut P a b N n) (min b (Real.log n)) else cut P a b N n

private theorem cut_le_end (P : PlaceChoices) {a b : ℝ} (hab : a ≤ b) (N n : ℕ) :
    cut P a b N n ≤ b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [cut]
    split_ifs <;> first | exact le_rfl | exact max_le ih (min_le_left _ _) | exact ih

theorem cut_mono (P : PlaceChoices) {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Monotone (cut P a b N) := by
  apply monotone_nat_of_le_succ
  intro n
  change cut P a b N n ≤ _
  conv_rhs => rw [cut]
  split_ifs <;> first | exact cut_le_end P hab N n | exact le_max_left _ _ | exact le_rfl

private theorem cut_le_position (P : PlaceChoices) (a b : ℝ) (N n : ℕ) (hn : n ≤ N) :
    cut P a b N n ≤ max a (Real.log n) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have earlier := ih (by omega)
    have hlog : Real.log (n:ℝ) ≤ Real.log ((n+1:ℕ):ℝ) := by
      cases n with
      | zero => simp
      | succ n => apply Real.log_le_log (by positivity); exact_mod_cast Nat.le_succ _
    have hm := max_le_max_left a hlog
    rw [cut, ite_eq_right (by omega : ¬ N ≤ n)]
    split_ifs
    · exact max_le (earlier.trans hm) ((min_le_right _ _).trans (hlog.trans (le_max_right _ _)))
    · exact earlier.trans hm

theorem cut_hits_green (P : PlaceChoices) {a b : ℝ} {N p : ℕ} (hp : p < N)
    (hg : greenStep P p) (ha : a ≤ Real.log p) (hb : Real.log p ≤ b) :
    cut P a b N (p+1) = Real.log p := by
  have h := cut_le_position P a b N p hp.le
  rw [max_eq_right ha] at h
  rw [cut, ite_eq_right (not_le.mpr hp), ite_eq_left hg, min_eq_right hb, max_eq_right h]

theorem non_green_repeats_cut (P : PlaceChoices) (a b : ℝ) {N p : ℕ}
    (hp : p < N) (h : ¬ greenStep P p) : cut P a b N (p+1) = cut P a b N p := by
  rw [cut, ite_eq_right (not_le.mpr hp), ite_eq_right h]

/-- Each positive first-arrival rank within the window lands on the partition. -/
theorem cut_hits_every_green_rank (P : PlaceChoices) {a b : ℝ} {N j p : ℕ}
    (hj : FirstRank (traceCount P 2) (j+1) p) (hp : p < N)
    (ha : a ≤ Real.log p) (hb : Real.log p ≤ b) :
    cut P a b N (p+1) = Real.log p := by
  apply cut_hits_green P hp _ ha hb
  obtain ⟨hreached,hfirst⟩ := hj
  cases p with
  | zero =>
    have hzero : traceCount P 2 0 = 0 := by simp [traceCount,Nat.not_prime_zero]
    omega
  | succ n =>
    have hprev := hfirst n (Nat.lt_succ_self n)
    by_contra h
    change ¬ (((n+1).Prime ∧ n+1 ≠ 23) ∧ decodedPrimeTrace P (n+1) = 2) at h
    have heq : traceCount P 2 (n+1) = traceCount P 2 n := by
      unfold traceCount
      rw [range_add_one (n := n+1), filter_insert, ite_eq_right h]
    omega

/-- All local smaller volumes plus the ordered-path join, including both
partial end blocks. The cap counts every prime that could enter the window. -/
def area (P : PlaceChoices) (a b : ℝ) : ℝ :=
  let N := ⌊Real.exp b⌋₊ + 1
  let t := cut P a b N
  (∑ n ∈ range (N+1), min (posBlock (t n) (t (n+1))) (negBlock (t n) (t (n+1)))) +
    joinCost (range (N+1)) (fun n => paintedBlockNet (paintedPath (sexticStep P))
      N (t n) (t (n+1)))

theorem area_eq_full_window (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    area P a b = min (posBlock a b) (negBlock a b) := by
  let N := ⌊Real.exp b⌋₊ + 1
  let t := cut P a b N
  have hstart : t 0 = a := rfl
  have hend : t (N+1) = b := by simp [t,cut]
  have hcap : Real.exp b < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (Real.exp b)
  have h := sextic_partition_min_eq P t (cut_mono P hab N) (hstart ▸ ha) (N+1) N
    (hend.symm ▸ hcap)
  rw [hstart,hend] at h
  unfold area
  exact h.symm

theorem area_eq_sextic_volume (P : PlaceChoices) {δ U : ℝ} (hδ : 0 < δ) (hU : 0 ≤ U) :
    area P U ((1+δ)*U) = sexticSmallerDiskVolume δ U :=
  area_eq_full_window P hU (by nlinarith [mul_nonneg hδ.le hU])

/-- The original integer-cut bound holds for the joined area across any
number of green ranks, in particular at every pair of consecutive ranks. -/
theorem area_le_gap_sq (places : PlaceChoices) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    area places (Real.log p) (Real.log q) ≤
      2 * Real.log q * ((q : ℝ) - p)^2 / ((p : ℝ) * Real.sqrt p) := by
  rw [area_eq_full_window places (Real.log_natCast_nonneg p)
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpq))]
  exact smaller_volume_le_marker_gap_sq places hp hpq

/-- The existing unconditional marker estimate, with all actual green ranks
and the two partial end blocks built into the partition. -/
theorem area_le_marker_join_and_drift (P : PlaceChoices) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    let N := ⌊Real.exp b⌋₊ + 1
    let t := cut P a b N
    area P a b ≤ joinCost (range (N+1)) (fun i => leftScoreNet P N (t i) (t (i+1))) +
      2 * ∑ i ∈ range (N+1), blockDriftBound (t i) (t (i+1)) := by
  let N := ⌊Real.exp b⌋₊ + 1
  let t := cut P a b N
  have hs : t 0 = a := rfl
  have he : t (N+1) = b := by simp [t,cut]
  have hN : Real.exp b < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (Real.exp b)
  have bound := smaller_volume_le_marker_join_add_drift P t (cut_mono P hab N)
    (hs ▸ ha) (N+1) N (he.symm ▸ hN)
  rw [hs,he] at bound
  exact (area_eq_full_window P ha hab).le.trans bound

def CofinalGreenRankArea (P : PlaceChoices) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    area P U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem cofinal_green_rank_area_iff (P : PlaceChoices) :
    CofinalGreenRankArea P ↔ CofinalSexticVolumes := by
  constructor <;> intro h κ hk hk' <;> obtain ⟨δ,hδ,good⟩ := h κ hk hk' <;>
    refine ⟨δ,hδ,fun t => ?_⟩ <;> obtain ⟨U,hU,hA⟩ := good (max t 0) <;>
    refine ⟨U,(le_max_left _ _).trans hU,?_⟩
  · rwa [← area_eq_sextic_volume P hδ ((le_max_right _ _).trans hU)]
  · rwa [area_eq_sextic_volume P hδ ((le_max_right _ _).trans hU)]

/-- A stronger target imposing the budget at every sufficiently late start in
every green rank. The strict upper prime cutoff uses ceiling minus one. -/
def EveryRankBudget (P : PlaceChoices) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∃ v : ℝ,
    ∀ j : ℕ, ∀ U ≥ v, traceCount P 2 (⌈Real.exp U⌉₊ - 1) = j →
      area P U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem every_rank_iff_all_late_starts (P : PlaceChoices) :
    EveryRankBudget P ↔ ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∃ v : ℝ, ∀ U ≥ v,
      area P U ((1+δ)*U) ≤ Real.exp (κ*U) := by
  constructor <;> intro h κ hk hk' <;> obtain ⟨δ,hδ,v,good⟩ := h κ hk hk'
  · exact ⟨δ,hδ,v,fun U hU => good _ U hU rfl⟩
  · exact ⟨δ,hδ,v,fun _ U hU _ => good U hU⟩

theorem cofinal_of_every_rank (P : PlaceChoices) (h : EveryRankBudget P) :
    CofinalGreenRankArea P := by
  intro κ hk hk'
  obtain ⟨δ,hδ,v,all⟩ := h κ hk hk'
  exact ⟨δ,hδ,fun t => ⟨max t v,le_max_left _ _,all _ _ (le_max_right _ _) rfl⟩⟩

theorem every_rank_of_waits (P : PlaceChoices)
    (h : ∀ ε : ℝ, 0 < ε → HasRankWait P (1/2+ε)) : EveryRankBudget P := by
  intro κ hk _
  obtain ⟨v,hv⟩ := total_volume_of_rank_wait P hk (h (κ/2) (by positivity))
  refine ⟨1/2,by norm_num,max v 0,fun j U hu _ => ?_⟩
  have hU := (le_max_right _ _).trans hu
  have hs := hv U ((le_max_left _ _).trans hu)
  rw [area_eq_full_window P hU (by nlinarith), show (1+1/2:ℝ)*U = 3*U/2 by ring]
  have hn : 0 ≤ negBlock U (3*U/2) := by
    have hmeas : Measurable exactTraceReading := by
      rw [funext exactTraceReading_eq]
      exact discriminant23_classFactor_primeWindow_poleData.meas
    have hm : Measurable (fun u => -exactTraceReading u) := hmeas.neg
    rw [negBlock,signed_disk_volume_eq hm]
    exact integral_nonneg (fun _ => le_max_right _ _)
  exact (min_le_left _ _).trans ((le_add_of_nonneg_right hn).trans hs)

end
end PrimeHorn.AllRanks

#print axioms PrimeHorn.AllRanks.cut_hits_every_green_rank
#print axioms PrimeHorn.AllRanks.non_green_repeats_cut
#print axioms PrimeHorn.AllRanks.area_eq_full_window
#print axioms PrimeHorn.AllRanks.area_le_gap_sq
#print axioms PrimeHorn.AllRanks.area_le_marker_join_and_drift
#print axioms PrimeHorn.AllRanks.cofinal_green_rank_area_iff
#print axioms PrimeHorn.AllRanks.cofinal_of_every_rank
#print axioms PrimeHorn.AllRanks.every_rank_iff_all_late_starts
#print axioms PrimeHorn.AllRanks.every_rank_of_waits

