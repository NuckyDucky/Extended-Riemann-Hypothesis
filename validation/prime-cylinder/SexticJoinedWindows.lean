import GreenBlockVolume
import SexticGreenRotations
import PrimeHornFlip829
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeHorn.GreenBlockVolume
noncomputable section
open Filter FieldTarget
open SuperZetaResearch.LiuComparison

/-- This bound is for the total smaller volume, including every actual
green block and the cost of joining them. Both endpoints are integer cutoffs. -/
theorem joined_windows_below_power (P : PlaceChoices) {α κ : ℝ} (hk : 0 < κ)
    (hk' : κ < 1/2) (ha : α < 3/4 + κ/2) :
    ∃ T : ℝ, ∀ p q : ℕ, T ≤ p → p ≤ q → (q:ℝ)-p ≤ (p:ℝ)^α →
      AllRanks.area P (Real.log p) (Real.log q) < (p:ℝ)^κ := by
  let e := κ+3/2-2*α
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨T,hrate⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ) < 1/8))
  refine ⟨max T 2,fun p q hT hpq gap => ?_⟩
  have hp2 := (le_max_right T 2).trans hT
  have hp : (0:ℝ) < p := by linarith
  have hq : (0:ℝ) < q := hp.trans_le (Nat.cast_le.mpr hpq)
  have logs := Real.log_natCast_nonneg p
  have rpos := Real.rpow_pos_of_pos hp e
  have small : 4*Real.log p < (p:ℝ)^e := by
    have r := hrate (p:ℝ) ((le_max_left T 2).trans hT)
    simp only [Real.norm_eq_abs, abs_of_nonneg logs, abs_of_pos rpos] at r
    linarith
  have hα : α ≤ 1 := by linarith
  have sizeP : (p:ℝ)^α ≤ p := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p) hα)
  have hl : Real.log q ≤ 2*Real.log p := by
    have hq2 : (q:ℝ) ≤ 2*p := by linarith
    have hlog := Real.log_le_log hq hq2
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hlog
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hp2]
  have g0 : (0:ℝ) ≤ (q:ℝ)-p := sub_nonneg.mpr (Nat.cast_le.mpr hpq)
  have hs : ((q:ℝ)-p)^2 ≤ (p:ℝ)^(α+α) := by
    rw [Real.rpow_add hp, ← sq]
    exact pow_le_pow_left₀ g0 gap 2
  have product : (p:ℝ)^e * (p:ℝ)^(α+α) = (p:ℝ)^κ * ((p:ℝ)*Real.sqrt p) := by
    rw [← Real.rpow_add hp, show e+(α+α) = κ+(1+1/2) by dsimp [e]; ring,
        Real.rpow_add hp κ, Real.rpow_add hp 1, Real.rpow_one, Real.sqrt_eq_rpow]
  apply (AllRanks.area_le_gap_sq P (Nat.cast_pos.mp hp) hpq).trans_lt
  apply (div_lt_iff₀ (mul_pos hp (Real.sqrt_pos.2 hp))).2
  calc
    2*Real.log q*((q:ℝ)-p)^2 ≤ 4*Real.log p*((p:ℝ)^(α+α)) :=
      mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
    _ < (p:ℝ)^e*(p:ℝ)^(α+α) := mul_lt_mul_of_pos_right small (Real.rpow_pos_of_pos hp _)
    _ = _ := product

/-- On every sufficiently late window of additive length at most p^(3/4),
the upper bound includes all joins and holds for every allowed spire
shift schedule, even one selected after the window is known. -/
theorem three_quarter_window_all_rotations (P : PlaceChoices) (v : ℕ → ℝ)
    (hv : ∀ p : ℕ, Real.pi < (p:ℝ) → |v p - Real.log p| ≤ Real.pi/((p:ℝ)-Real.pi))
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) :
    ∃ T : ℝ, ∀ p q : ℕ, T ≤ p → p ≤ q → (q:ℝ)-p ≤ (p:ℝ)^(3/4:ℝ) →
      ∀ h : ℕ → ℝ, (∀ g : ℕ, (h g)^2 ≤ g) →
        SexticRotation.markedVolume (SexticRotation.blockMarks P v h)
          (Real.log q / Real.log p - 1) (Real.log p) < (p:ℝ)^κ := by
  have half : 0 < κ/2 := by linarith
  obtain ⟨T,good⟩ := joined_windows_below_power P (α := 3/4) half
    (by linarith) (by linarith)
  have err := (SuperZeta.CylinderWindowStability.error_tends_to_zero (2*Real.pi)).eventually_lt_const
    (by norm_num : (0:ℝ)<1)
  obtain ⟨t,ht⟩ := eventually_atTop.1 err
  refine ⟨max (max T (4*Real.pi)) (Real.exp (max t (1/(κ/2)))),fun p q large pq gap h cap => ?_⟩
  have lo := (le_max_left (max T (4*Real.pi)) _).trans large
  have cutoff := (le_max_right T (4*Real.pi)).trans lo
  have hp : (0:ℝ)<p := lt_of_lt_of_le (by positivity : 0<4*Real.pi) cutoff
  have height := (Real.le_log_iff_exp_le hp).2 ((le_max_right _ _).trans large)
  have hlog : 0 < Real.log p := (by positivity : 0 < 1/(κ/2)).trans_le ((le_max_right t _).trans height)
  let δ := Real.log q / Real.log p - 1
  have hd : 0 ≤ δ := sub_nonneg.mpr ((le_div_iff₀ hlog).2
    (by simpa using (Real.log_le_log hp (Nat.cast_le.mpr pq))))
  have he : (1+δ)*Real.log p = Real.log q := by
    calc (1+δ)*Real.log p = (Real.log q / Real.log p)*Real.log p := by dsimp [δ]; ring
         _ = _ := div_mul_cancel₀ _ hlog.ne'
  have errU := (SexticRotation.actual_marked_volume_error (2*Real.pi) _
    (SexticRotation.block_marks_bound P v h hv cap) δ (Real.log p) hd hlog.le
    (by simpa only [Real.exp_log hp] using cutoff)).trans_lt (ht _ ((le_max_left t _).trans height))
  have close := (abs_lt.mp errU).2
  have harea := AllRanks.area_eq_full_window P hlog.le (Real.log_le_log hp (Nat.cast_le.mpr pq))
  have raw : sexticSmallerDiskVolume δ (Real.log p) = AllRanks.area P (Real.log p) (Real.log q) := by
    rw [harea]
    unfold sexticSmallerDiskVolume posBlock negBlock
    rw [he]
  rw [raw] at close
  have bound := good p q ((le_max_left T _).trans lo) pq gap
  have bigh := (div_le_iff₀ half).1 ((le_max_right t _).trans height)
  have two : 2 ≤ (p:ℝ)^(κ/2) := by
    rw [Real.rpow_def_of_pos hp]
    linarith [Real.add_one_le_exp (Real.log p*(κ/2))]
  change SexticRotation.markedVolume _ δ _ < _
  calc _ < (p:ℝ)^(κ/2)+1 := by linarith only [close,bound]
       _ ≤ (p:ℝ)^(κ/2)*(p:ℝ)^(κ/2) := by nlinarith [sq_nonneg ((p:ℝ)^(κ/2)-1)]
       _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

/-- At a concrete green-to-green join the smaller side switches and the
joined volume is positive. Its entire cost is still strictly below one. -/
theorem joined_821_853 (P : PlaceChoices) :
    0 < AllRanks.area P (Real.log 821) (Real.log 853) ∧
    AllRanks.area P (Real.log 821) (Real.log 853) < 5/8 := by
  have hpq : Real.log 821 ≤ Real.log 853 := Real.log_le_log (by norm_num) (by norm_num)
  constructor
  · rw [AllRanks.area_eq_full_window P (Real.log_nonneg (by norm_num)) hpq]
    exact Flip829.zero_local_minima_positive_join.2.2
  · have hlog : Real.log 853 < 7 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<853) (by norm_num : (853:ℝ) ≤ 2^10)
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith [Real.log_two_lt_d9]
    have hr : 28 < Real.sqrt 821 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤821), Real.sqrt_nonneg 821]
    have est := AllRanks.area_le_gap_sq P (p := 821) (q := 853) (by decide) (by decide)
    push_cast at est
    apply est.trans_lt
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hr, hlog]

end
end PrimeHorn.GreenBlockVolume

#print axioms PrimeHorn.GreenBlockVolume.joined_windows_below_power
#print axioms PrimeHorn.GreenBlockVolume.three_quarter_window_all_rotations
#print axioms PrimeHorn.GreenBlockVolume.joined_821_853
