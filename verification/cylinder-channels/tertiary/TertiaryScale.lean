import TertiaryLiu

/-! Sensitivity of the one-sided lift test to the scale. We compare two
fixed scales on one interval, then package a sufficient all-field test
on log-weighted suffix counts with the scale fixed before enumeration. -/
namespace FieldTarget.PrimePairs.TertiaryScale
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open TertiaryWindow TertiaryBridge TertiaryLiu
open scoped Classical
noncomputable section

def reading (a : ℕ → ℝ) (tag : ℕ → Bool) (s U V : ℝ) :=
  moment U V (fun m => readout tag a (tilt s U V m) m)

theorem scale_increases (a : ℕ → ℝ) (tag : ℕ → Bool)
    {s t U V : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hu : 0 ≤ U) :
    reading a tag s U V ≤ reading a tag t U V := by
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (clip_bounds hu hm).2.2.2
  change max 1 (readout tag a (tilt s U V m) m) ≤ max 1 (readout tag a (tilt t U V m) m)
  rw [readout_eq,readout_eq,← exp_pos_cap,← exp_pos_cap]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ tilt s U V m := mul_nonneg hs (Real.exp_pos _).le
  have h2 : 0 ≤ tilt t U V m := mul_nonneg (hs.trans hst) (Real.exp_pos _).le
  have hh (u : ℝ) (h : 0 ≤ u) : max (u * score a m) 0 = u * max (score a m) 0 := by
    rw [mul_max_of_nonneg _ _ h,mul_zero]
  rw [hh _ h1,hh _ h2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le)
    (le_max_right _ _)

theorem rebound_sensitive (a : ℕ → ℝ) (tag : ℕ → Bool)
    {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V)
    (h17 : reading a tag (1/17) U V / Real.exp 1 ≤ 70927241007740902467 / 10^22)
    (hArea : 1203124464319582250372 / 10^22 ≤ positiveAreaCellSum (score a) (1/2) U V)
    (lo : 73289531772354339707 / 10^22 ≤ V-U)
    (hi : V-U ≤ 73289533020722492964 / 10^22) :
    reading a tag (1/17) U V < (V-U)*Real.exp 1 ∧
    (V-U)*Real.exp 1 < reading a tag (1/16) U V ∧
    positiveAreaCellSum (score a) (1/2) U V < 12057636/100000000 := by
  obtain ⟨hc, hc'⟩ := enclosure_input h17 lo
  refine ⟨(div_lt_iff₀ (Real.exp_pos _)).mp hc', ?_, ?_⟩
  · by_contra! h
    have ht := readout_area tag a hu hv (by norm_num : (0:ℝ) < 1/16) (b := 1) h
    linarith only [ht,hArea,hi]
  · have he : (967768/1000000:ℝ)*Real.exp 1 ≤ Real.exp (967768/1000000) := by
      have hh := tangent_lower 1 (967768/1000000)
      linarith only [hh]
    have hc1 := (div_lt_iff₀ (Real.exp_pos 1)).mp hc
    rw [mul_comm (967768/1000000:ℝ),mul_assoc] at hc1
    have hc2 := hc1.le.trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hv))
    have ht := readout_area tag a hu hv (by norm_num : (0:ℝ) < 1/17)
      (b := 967768/1000000) hc2
    linarith only [ht,hi]

def SuffixBudget (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    let V := (1+δ)*U
    let s := Real.exp (-(κ/2*U))
    moment U V (fun m => suffixMean K L (tilt s U V m) m) ≤ (V-U)*Real.exp 1

theorem lift_of_suffix (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (tag : ℕ → Bool) (h : SuffixBudget K L) :
    LiftBudget tag (weight K L) := by
  intro κ hk hk'
  obtain ⟨δ,hd,g⟩ := h κ hk hk'
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hz⟩ := g t
  exact ⟨U,hU,hu,(moment_comparison K L tag _ hu).trans hz⟩

theorem supplied_erh_of_suffix_budget
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      SuffixBudget (base L) L) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_lift
  intro L _ _ _ root inc
  exact ⟨fun _ => false, lift_of_suffix (base L) L _ (h L root inc)⟩

end
end FieldTarget.PrimePairs.TertiaryScale

#print axioms FieldTarget.PrimePairs.TertiaryScale.scale_increases
#print axioms FieldTarget.PrimePairs.TertiaryScale.rebound_sensitive
#print axioms FieldTarget.PrimePairs.TertiaryScale.lift_of_suffix
#print axioms FieldTarget.PrimePairs.TertiaryScale.supplied_erh_of_suffix_budget
