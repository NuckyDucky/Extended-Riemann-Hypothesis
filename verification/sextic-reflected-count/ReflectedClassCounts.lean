import Gauss23StripReflection
import DirectAbelianScope
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Count allowances for reflected off-line zeros of the discriminant −23 class fold. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex
open scoped ComplexConjugate

noncomputable section

local notation "classCount" => discriminant23CharacterCountingFunction.stripZeroCount
local notation "L23" => Discriminant23GaloisField

/-- Reflection identifies the two vertical edge readings and the two halves
of each horizontal phase slope wherever the fold is nonzero. -/
theorem discriminant23_logDeriv_same_height_reflection (w : ℂ) :
    deriv discriminant23CharacterFold (1 - conj w) / discriminant23CharacterFold (1 - conj w) =
      -conj (deriv discriminant23CharacterFold w / discriminant23CharacterFold w) := by
  let f := discriminant23CharacterFold
  have hc : conj ∘ f ∘ conj = f := by
    funext z
    simp only [Function.comp_apply, f, discriminant23_characterFold_conj, Complex.conj_conj]
  have hd := congrFun (deriv_conj_conj (f := f)) (conj w)
  rw [hc] at hd
  have hc' : deriv f (conj w) = conj (deriv f w) := by
    simpa only [Function.comp_apply, Complex.conj_conj] using hd
  have hs : (fun z : ℂ ↦ f (1 - z)) = f := funext discriminant23_characterFold_one_sub
  have hr := deriv_comp_const_sub f 1 (conj w)
  rw [hs] at hr
  have hd' : deriv f (1 - conj w) = -conj (deriv f w) := by
    simpa only [neg_neg, hc'] using (congrArg Neg.neg hr).symm
  change deriv f (1 - conj w) / _ = -conj (deriv f w / _)
  rw [hd', discriminant23_characterFold_same_height_reflection, map_div₀, neg_div]

private theorem split_count (f : NonzeroEntireFunction) (T : ℝ) (p q : ℂ → Prop) :
    f.stripZeroCount T p =
      f.stripZeroCount T (fun z ↦ p z ∧ q z) +
      f.stripZeroCount T (fun z ↦ p z ∧ ¬ q z) := by
  classical
  simp only [NonzeroEntireFunction.stripZeroCount, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : p z <;> by_cases hq : q z <;> simp [hp, hq]

private theorem reflection_pair (T : ℝ) (p : ℝ → Prop) {w : ℂ}
    (hw : w ∈ discriminant23CharacterCountingFunction.stripZeros T) (hoff : w.re ≠ 1 / 2) (hp : p w.im) :
    2 ≤ classCount T (fun z ↦ p z.im ∧ z.re ≠ 1 / 2) := by
  classical
  obtain ⟨h0, h1, ht, hz⟩ := (discriminant23CharacterCountingFunction.mem_stripZeros T w).mp hw
  let v : ℂ := 1 - conj w
  have vr : v.re = 1 - w.re := by simp [v]
  have vi : v.im = w.im := by simp [v]
  have hvz : discriminant23CharacterCountingFunction v = 0 := by
    change discriminant23CharacterFold (1 - conj w) = 0
    change discriminant23CharacterFold w = 0 at hz
    rw [discriminant23_characterFold_same_height_reflection, hz, map_zero]
  have hv : v ∈ discriminant23CharacterCountingFunction.stripZeros T := (discriminant23CharacterCountingFunction.mem_stripZeros T v).mpr
    ⟨by linarith only [vr, h1], by linarith only [vr, h0], vi ▸ ht, hvz⟩
  have hvoff : v.re ≠ 1 / 2 := by intro e; apply hoff; linarith only [vr, e]
  have hne : w ≠ v := by
    intro e
    apply hoff
    linarith only [vr, congrArg Complex.re e]
  let s := (discriminant23CharacterCountingFunction.stripZeros T).filter (fun z ↦ p z.im ∧ z.re ≠ 1 / 2)
  have hpair : ({w, v} : Finset ℂ) ⊆ s := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hw, hp, hoff⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hv, vi ▸ hp, hvoff⟩)⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := analyticOrderNatAt discriminant23CharacterCountingFunction.toFun) hpair (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsum
  have positive (z : ℂ) (hz' : discriminant23CharacterCountingFunction z = 0) : 0 < analyticOrderNatAt discriminant23CharacterCountingFunction.toFun z :=
    Nat.pos_iff_ne_zero.mpr (fun h ↦ ((discriminant23CharacterCountingFunction.orderNat_eq_zero_iff z).mp h) hz')
  have hcount : classCount T (fun z ↦ p z.im ∧ z.re ≠ 1 / 2) =
      ∑ z ∈ s, analyticOrderNatAt discriminant23CharacterCountingFunction.toFun z := by
    unfold NonzeroEntireFunction.stripZeroCount
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext z
    simp [s]
  rw [hcount]
  have hwpos := positive w hz
  have hvpos := positive v hvz
  omega

/-- A certified upper bound for all class zeros on a height band and a lower
bound for its line zeros may differ by one. A reflected off-line pair cannot fit. -/
theorem discriminant23_band_line_of_count_bounds (a b : ℝ) (upper lower : ℕ)
    (hU : classCount b (fun z ↦ a < z.im) ≤ upper)
    (hL : lower ≤ classCount b (fun z ↦ a < z.im ∧ z.re = 1 / 2))
    (hgap : upper < lower + 2) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1)
    (ht : |w.im| ≤ b) (ha : a < w.im) (hz : discriminant23CharacterFold w = 0) :
    w.re = 1 / 2 := by
  by_contra hoff
  have hpair := reflection_pair b (fun t ↦ a < t) ((discriminant23CharacterCountingFunction.mem_stripZeros b w).mpr ⟨h0, h1, ht, hz⟩) hoff ha
  have hsplit := split_count discriminant23CharacterCountingFunction b (fun z ↦ a < z.im) (fun z ↦ z.re = 1 / 2)
  simp only [ne_eq] at hpair
  omega

/-- Given the winding identity for a band, only an upper bound on forward
phase travel and a lower bound on the number of line zeros are needed. -/
theorem discriminant23_band_line_of_phase_budget (a b forward backward : ℝ) (lower : ℕ)
    (hwinding : (classCount b (fun z ↦ a < z.im) : ℝ) = forward - backward)
    (hback : 0 ≤ backward) (hbudget : forward < (lower : ℝ) + 2)
    (hline : lower ≤ classCount b (fun z ↦ a < z.im ∧ z.re = 1 / 2))
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) (ht : |w.im| ≤ b)
    (ha : a < w.im) (hz : discriminant23CharacterFold w = 0) : w.re = 1 / 2 := by
  apply discriminant23_band_line_of_count_bounds a b _ lower (Nat.le_refl _) hline ?_ h0 h1 ht ha hz
  exact_mod_cast (show (classCount b (fun z ↦ a < z.im) : ℝ) < (lower : ℝ) + 2 by
    linarith only [hwinding, hback, hbudget])

private theorem conjugate_mem {T : ℝ} {w : ℂ} (hw : w ∈ discriminant23CharacterCountingFunction.stripZeros T) :
    conj w ∈ discriminant23CharacterCountingFunction.stripZeros T := by
  obtain ⟨h0, h1, ht, hz⟩ := (discriminant23CharacterCountingFunction.mem_stripZeros T w).mp hw
  apply (discriminant23CharacterCountingFunction.mem_stripZeros T _).mpr
  refine ⟨h0, h1, by simpa only [Complex.conj_im, abs_neg] using ht, ?_⟩
  change discriminant23CharacterFold (conj w) = 0
  change discriminant23CharacterFold w = 0 at hz
  rw [discriminant23_characterFold_conj, hz, map_zero]

/-- After a certified prefix, a cover of the remaining positive heights by
bands each passing the local allowance proves the line statement for the sextic.
The bands may overlap and their widths may vary. -/
theorem discriminant23_dedekindRH_of_positive_band_cover (T₀ : ℝ)
    (hprefix : classCount T₀ (fun _ ↦ True) =
      classCount T₀ (fun z ↦ z.re = 1 / 2))
    (hcover : ∀ t > T₀, ∃ (a b : ℝ) (upper lower : ℕ), a < t ∧ t ≤ b ∧
      classCount b (fun z ↦ a < z.im) ≤ upper ∧
      lower ≤ classCount b (fun z ↦ a < z.im ∧ z.re = 1 / 2) ∧
      upper < lower + 2) : DedekindZetaRH L23 := by
  apply (discriminant23_dedekindRH_iff_character linked_discriminant23_base).mpr
  intro w h0 h1 hz
  by_cases ht : |w.im| ≤ T₀
  · exact (discriminant23CharacterCountingFunction.stripCounts_equal_iff T₀).mp hprefix w h0 h1 ht hz
  obtain ⟨a, b, upper, lower, ha, hb, hU, hL, hgap⟩ := hcover |w.im| (lt_of_not_ge ht)
  by_cases hpos : 0 ≤ w.im
  · rw [abs_of_nonneg hpos] at ha
    exact discriminant23_band_line_of_count_bounds a b upper lower hU hL hgap h0 h1 hb ha hz
  · have hi : (conj w).im = |w.im| := by rw [Complex.conj_im, abs_of_neg (lt_of_not_ge hpos)]
    apply discriminant23_band_line_of_count_bounds a b upper lower hU hL hgap (w := conj w)
      h0 h1 (by simpa only [Complex.conj_im, abs_neg] using hb) (by rwa [hi])
    rw [discriminant23_characterFold_conj, hz, map_zero]

/-- At signed heights one off-line class zero forces at least four excess
zeros in every cumulative count that includes its height. -/
theorem discriminant23_class_four_of_off_line {T : ℝ} {w : ℂ} (hw : w ∈ discriminant23CharacterCountingFunction.stripZeros T)
    (hoff : w.re ≠ 1 / 2) :
    classCount T (fun z ↦ z.re = 1 / 2) + 4 ≤ classCount T (fun _ ↦ True) := by
  obtain ⟨h0, h1, _, hz⟩ := (discriminant23CharacterCountingFunction.mem_stripZeros T w).mp hw
  have hIm : w.im ≠ 0 := by
    intro he
    have hbound := (discriminant23_fold_bounds_to_seven_sixths h0.le h1.le
      (show |w.im| ≤ 7 / 6 by rw [he]; norm_num)).2
    change discriminant23CharacterFold w = 0 at hz
    rw [hz, Complex.zero_re] at hbound
    norm_num at hbound
  obtain ⟨u, hu, hur, hui⟩ : ∃ u ∈ discriminant23CharacterCountingFunction.stripZeros T, u.re ≠ 1 / 2 ∧ 0 < u.im := by
    rcases lt_or_gt_of_ne hIm with hn | hp
    · exact ⟨conj w, conjugate_mem hw, hoff, by simpa only [Complex.conj_im, neg_pos] using hn⟩
    · exact ⟨w, hw, hoff, hp⟩
  have hp := reflection_pair T (fun t ↦ 0 < t) hu hur hui
  have hn := reflection_pair T (fun t ↦ ¬ 0 < t) (conjugate_mem hu) hur
    (by simpa only [Complex.conj_im, not_lt, neg_nonpos] using hui.le)
  have hAbs := split_count discriminant23CharacterCountingFunction T (fun _ ↦ True) (fun z ↦ z.re = 1 / 2)
  simp only [true_and] at hAbs
  have hOff := split_count discriminant23CharacterCountingFunction T (fun z ↦ z.re ≠ 1 / 2) (fun z ↦ 0 < z.im)
  simp only [and_comm (a := _ ≠ _)] at hOff
  simp only [ne_eq] at hOff hp hn
  omega

/-- Complete signed class counts with up to three units of slack at
arbitrarily high checkpoints suffice for RH of the actual sextic field. -/
theorem discriminant23_dedekindRH_iff_cofinal_gap_lt_four :
    DedekindZetaRH L23 ↔ ∀ H : ℝ, ∃ T ≥ H,
      classCount T (fun _ ↦ True) < classCount T (fun z ↦ z.re = 1 / 2) + 4 := by
  rw [discriminant23_dedekindRH_iff_character linked_discriminant23_base]
  constructor
  · intro h H
    have he := (discriminant23CharacterCountingFunction.stripCounts_equal_iff H).mpr (fun w h0 h1 _ hz ↦ h w h0 h1 hz)
    exact ⟨H, le_rfl, by omega⟩
  · intro h w h0 h1 hz
    obtain ⟨T, hT, hgap⟩ := h |w.im|
    by_contra hoff
    have h4 := discriminant23_class_four_of_off_line
      ((discriminant23CharacterCountingFunction.mem_stripZeros T w).mpr ⟨h0, h1, hT, hz⟩) hoff
    omega

/-- Squaring the class factor doubles the minimum deficit in the sextic count. -/
theorem discriminant23_sextic_eight_of_off_line {T : ℝ} {w : ℂ}
    (h0 : 0 < w.re) (h1 : w.re < 1) (ht : |w.im| ≤ T) (hoff : w.re ≠ 1 / 2)
    (hz : mixedThetaContinuation L23 w = 0) :
    (mixedThetaCountingFunction L23).stripZeroCount T (fun z ↦ z.re = 1 / 2) + 8 ≤
      (mixedThetaCountingFunction L23).stripZeroCount T (fun _ ↦ True) := by
  have hb := (dedekindZetaRH_iff_strip
    (mixedThetaContinuation_isDedekind (discriminant23QuadraticSubfield : Type))).mp
    linked_discriminant23_base
  have hc := ((discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mp hz).resolve_left
    (fun hz' ↦ hoff (hb w h0 h1 hz'))
  have h4 := discriminant23_class_four_of_off_line ((discriminant23CharacterCountingFunction.mem_stripZeros T w).mpr ⟨h0, h1, ht, hc⟩) hoff
  have hbCount := split_count (mixedThetaCountingFunction (discriminant23QuadraticSubfield : Type))
    T (fun _ ↦ True) (fun z ↦ z.re = 1 / 2)
  simp only [true_and] at hbCount
  rw [discriminant23_stripZeroCount_eq_base_add_character,
    discriminant23_stripZeroCount_eq_base_add_character]
  omega

end
end FieldTarget

#print axioms FieldTarget.discriminant23_logDeriv_same_height_reflection
#print axioms FieldTarget.discriminant23_band_line_of_count_bounds
#print axioms FieldTarget.discriminant23_band_line_of_phase_budget
#print axioms FieldTarget.discriminant23_dedekindRH_of_positive_band_cover
#print axioms FieldTarget.discriminant23_class_four_of_off_line
#print axioms FieldTarget.discriminant23_dedekindRH_iff_cofinal_gap_lt_four
#print axioms FieldTarget.discriminant23_sextic_eight_of_off_line
