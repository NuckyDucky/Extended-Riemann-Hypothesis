import SignedPrimePairDistance

/-! A one-sided criterion. We charge only the part of a positive shell
where the distant sum exceeds twice the deterministic near bound.
The loss in the positive-area integral is explicitly bounded. -/
namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

def bandCost (a : ℕ → ℝ) (H m : ℕ) : ℝ :=
  (2*(H:ℝ)+1) * diagonal a m

def peak (a : ℕ → ℝ) (H m : ℕ) : ℝ :=
  if 0 < score a m then Real.sqrt (distant a H m - 2*bandCost a H m) else 0

def rest (a : ℕ → ℝ) (H m : ℕ) : ℝ :=
  max (score a m) 0 - peak a H m

theorem peak_bounds (a : ℕ → ℝ) (H m : ℕ) :
    0 ≤ peak a H m ∧ 0 ≤ rest a H m ∧ (rest a H m)^2 ≤ 3*bandCost a H m := by
  have hd : 0 ≤ diagonal a m := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ bandCost a H m := mul_nonneg (by positivity) hd
  have ha : |(score a m)^2 - distant a H m| ≤ bandCost a H m := band_abs a H m
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  unfold rest peak
  by_cases hs : 0 < score a m
  · rw [ite_eq_left hs, max_eq_left hs.le]
    let x := distant a H m - 2*bandCost a H m
    change 0 ≤ Real.sqrt x ∧ 0 ≤ score a m - Real.sqrt x ∧
      (score a m - Real.sqrt x)^2 ≤ 3*bandCost a H m
    have hx : x ≤ (score a m)^2 := by dsimp [x]; linarith
    have ht : (score a m)^2 ≤ x + 3*bandCost a H m := by dsimp [x]; linarith
    have hr := Real.sqrt_nonneg x
    have hl : Real.sqrt x ≤ score a m := (Real.sqrt_le_iff.mpr ⟨hs.le,hx⟩)
    have ht' : x ≤ (Real.sqrt x)^2 := by
      rcases le_total 0 x with hx' | hx'
      · exact (Real.sq_sqrt hx').ge
      · exact hx'.trans (sq_nonneg _)
    exact ⟨hr,sub_nonneg.mpr hl,by nlinarith only [ht,ht',mul_nonneg hr (sub_nonneg.mpr hl)]⟩
  · rw [ite_eq_right hs, max_eq_right (le_of_not_gt hs)]
    exact ⟨le_rfl,by simp,by linarith only [hb]⟩

theorem peak_witness (a : ℕ → ℝ) (H m : ℕ) (h : 0 < peak a H m) :
    0 < score a m ∧ 2*bandCost a H m < distant a H m ∧
    bandCost a H m < (score a m)^2 := by
  unfold peak at h
  split at h
  next hs =>
    have hd := sub_pos.mp (Real.sqrt_pos.mp h)
    have ha : |(score a m)^2 - distant a H m| ≤ bandCost a H m := band_abs a H m
    exact ⟨hs,hd,by linarith [(abs_le.mp ha).1]⟩
  next => exact (lt_irrefl _ h).elim

/-- Distance zero deletes exactly the diagonal. -/
theorem distant_zero (a : ℕ → ℝ) (m : ℕ) :
    distant a 0 m = distinct a m := by
  unfold distant distinct
  refine sum_congr rfl fun p _ => ?_
  have hs : (shell m).filter (fun q => ¬ near 0 p q) = (shell m).erase p := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      obtain ⟨hmq,hn⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_erase.mpr ⟨?_,hmq⟩
      intro heq
      subst q
      exact hn ⟨le_rfl,le_rfl⟩
    · intro hq
      obtain ⟨hne,hmq⟩ := Finset.mem_erase.mp hq
      have hn : ¬ near 0 p q := by
        intro ht
        exact hne (Nat.le_antisymm ht.2 ht.1)
      exact Finset.mem_filter.mpr ⟨hmq,hn⟩
  rw [hs]

/-- A positive excess at any distance requires a strict three-diagonal
crossing. At zero distance use the exact identity rather than the band bound. -/
theorem peak_requires_three (a : ℕ → ℝ) (H m : ℕ) (h : 0 < peak a H m) :
    3*diagonal a m < (max (score a m) 0)^2 := by
  obtain ⟨hs,hf,hb⟩ := peak_witness a H m h
  rw [max_eq_left hs.le]
  cases H with
  | zero =>
    rw [distant_zero] at hf
    rw [split_square]
    simp only [bandCost, Nat.cast_zero, mul_zero, zero_add, one_mul] at hf
    linarith only [hf]
  | succ H =>
    have hd : 0 ≤ diagonal a m := sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_lt ?_ hb
    unfold bandCost
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) H)]) hd

theorem area_split (a : ℕ → ℝ) (H : ℕ) (U V : ℝ) :
    positiveAreaCellSum (score a) (1/2) U V =
    positiveAreaCellSum (peak a H) (1/2) U V +
    positiveAreaCellSum (rest a H) (1/2) U V := by
  unfold positiveAreaCellSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [max_eq_left (peak_bounds a H m).1, max_eq_left (peak_bounds a H m).2.1, rest]
  ring

theorem area_nonneg (f : ℕ → ℝ) {U V : ℝ} (hu : 0 ≤ U) :
    0 ≤ positiveAreaCellSum f (1/2) U V := by
  unfold positiveAreaCellSum
  refine sum_nonneg fun m hm => mul_nonneg (div_nonneg (le_max_right _ _) (by norm_num)) ?_
  have hw := sub_nonneg.mp (clip_bounds hu (show m ∈ cells U V from hm)).2.2.2
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hw]))

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem rest_area (H : ℕ) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    positiveAreaCellSum (rest (weight K L) H) (1/2) U V ≤
      (1/2 + 3*(2*(H:ℝ)+1)*(degreeSum K L * V)^2)*(V-U) := by
  rw [← total_width hu hv, mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hw := (clip_bounds hu hm).2.2.2
  have he : 0 ≤ mass U V m := sub_nonneg.mpr (Real.exp_le_exp.mpr
    (neg_le_neg (sub_nonneg.mp hw)))
  let a := weight K L
  have hd : 0 ≤ diagonal a m := sum_nonneg fun _ _ => sq_nonneg _
  have hd' : mass U V m * diagonal a m ≤ (degreeSum K L * V)^2 * width U V m := by
    refine (mul_le_mul_of_nonneg_right (mass_le U V m) hd).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (diagonal_bound K L hu hm) hw
  have hp := mul_le_mul_of_nonneg_left (peak_bounds a H m).2.2 he
  unfold bandCost at hp
  have hq := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 3*(2*(H:ℝ)+1))
  refine (cell_young (sub_nonneg.mp hw) (rest a H m)).trans ?_
  change width U V m / 2 + mass U V m * (rest a H m)^2 ≤ _
  linarith only [hp,hq]

def PeakBudget (a : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    positiveAreaCellSum (peak a ⌊Real.exp (κ*U)⌋₊) (1/2) U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem peak_iff_area :
    PeakBudget (weight K L) ↔ CofinalPositiveCellArea (score (weight K L)) := by
  constructor
  · intro h κ hk hk'
    obtain ⟨δ,hd,g⟩ := h (κ/2) (by linarith) (by linarith)
    let D := degreeSum K L
    obtain ⟨b,hb⟩ := eventually_atTop.mp (absorb_diagonal (4*D) δ (κ/2) hd (by linarith))
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,hu,hp⟩ := g (max t b)
    refine ⟨U,(le_max_left _ _).trans hU,hu,?_⟩
    let V := (1+δ)*U
    let E := Real.exp (κ/2*U)
    have hv : U ≤ V := by dsimp [V]; nlinarith [mul_nonneg hd.le hu]
    have he : 1 ≤ E := Real.one_le_exp (by positivity)
    have hf : (⌊E⌋₊:ℝ) ≤ E := Nat.floor_le (by linarith)
    have hcost : (1/2 + (4*D*V)^2)*(V-U) + 1 ≤ E := by
      have aux := hb U ((le_max_right _ _).trans hU)
      have h1 : 1 ≤ Real.exp (κ/2/2*U) := Real.one_le_exp (by positivity)
      change (1/2 + (4*D*V)^2)*(V-U) + Real.exp (κ/2/2*U) ≤ E at aux
      exact (add_le_add le_rfl h1).trans aux
    have hrow : 1/2 + 3*(2*(⌊E⌋₊:ℝ)+1)*(D*V)^2 ≤ E*(1/2+(4*D*V)^2) := by
      have h : 3*(2*(⌊E⌋₊:ℝ)+1) ≤ 16*E := by linarith
      linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg (D*V))]
    rw [area_split _ ⌊E⌋₊]
    refine (add_le_add hp (rest_area K L ⌊E⌋₊ hu hv)).trans ?_
    change E + (1/2 + 3*(2*(⌊E⌋₊:ℝ)+1)*(D*V)^2)*(V-U) ≤ _
    calc
      _ ≤ E * E := by
        linarith only [mul_le_mul_of_nonneg_right hrow (sub_nonneg.mpr hv),
          mul_le_mul_of_nonneg_left hcost (show 0 ≤ E by linarith)]
      _ = Real.exp (κ*U) := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  · intro h κ hk hk'
    obtain ⟨δ,hd,g⟩ := h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,hu,hp⟩ := g t
    refine ⟨U,hU,hu,?_⟩
    rw [area_split _ ⌊Real.exp (κ*U)⌋₊] at hp
    exact (le_add_of_nonneg_right (area_nonneg _ hu)).trans hp

theorem peak_iff_relative [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] :
    PeakBudget (weight K L) ↔ CofinalPositiveCellArea (relativeNonsplitPrimeCellScore K L) := by
  rw [peak_iff_area, cofinalRelativeNonsplitArea_iff_splitDifference]
  rw [show score (weight K L) = fun m => centeredSplitPrimeCellScore L m -
    centeredSplitPrimeCellScore K m from funext (degree_score K L)]

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.peak_bounds
#print axioms FieldTarget.PrimePairs.peak_witness
#print axioms FieldTarget.PrimePairs.distant_zero
#print axioms FieldTarget.PrimePairs.peak_requires_three
#print axioms FieldTarget.PrimePairs.area_split
#print axioms FieldTarget.PrimePairs.area_nonneg
#print axioms FieldTarget.PrimePairs.rest_area
#print axioms FieldTarget.PrimePairs.peak_iff_area
#print axioms FieldTarget.PrimePairs.peak_iff_relative
