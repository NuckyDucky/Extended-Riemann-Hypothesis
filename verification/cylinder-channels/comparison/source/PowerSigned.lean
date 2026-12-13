import PowerRate

/-! Signed recovery uses the difference of two one-base radical rates.
For each fixed finite log window, one exponent suffices for the whole
cell sum. The exponent may depend on the window. -/

namespace FieldTarget.PowerRadical
open OAI.NumberTheory.ABC PrimeHorn PrimePairs Filter DyadicPrimeWindow MeasureTheory
open scoped Topology
noncomputable section

def signedRadical (k m : ℕ) : ℝ :=
  8 * (Real.log ((radical (difference (turnProduct m) 1 k) : ℝ) /
    (radical (difference 1 (splitProduct m) k) : ℝ)) / (k:ℝ))

theorem signed_rate (P : PlaceChoices) (m : ℕ) :
    Tendsto (fun k : ℕ => signedRadical k m) atTop (𝓝 (score (restrictedMark P) m)) := by
  obtain ⟨ha,hb,_⟩ := cylinder_products m
  have h₁ := powered_rate_coprime ha (by decide : 0 < 1) (Nat.coprime_one_right _)
  have h₂ := powered_rate_coprime (by decide : 0 < 1) hb (Nat.coprime_one_left _)
  have hb₂ : 1 ≤ (splitProduct m)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [one_pow, max_eq_left (show 1 ≤ turnProduct m from ha)] at h₁
  rw [max_eq_right hb₂, Nat.cast_pow] at h₂
  have he := score_log_ratio P m
  rw [Real.log_div (by positivity) (by positivity)] at he
  rw [show score (restrictedMark P) m = 8 * (Real.log (turnProduct m) -
      Real.log ((splitProduct m : ℝ)^2)) by linarith only [he]]
  refine ((h₁.sub h₂).const_mul 8).congr' (Eventually.of_forall fun k => ?_)
  change 8 * (_ / (k:ℝ) - _ / (k:ℝ)) = signedRadical k m
  unfold signedRadical
  rw [Real.log_div (Nat.cast_ne_zero.mpr (radical_positive _).ne')
    (Nat.cast_ne_zero.mpr (radical_positive _).ne'), sub_div]

theorem signed_area_tendsto (P : PlaceChoices) (a U V : ℝ) :
    Tendsto (fun k : ℕ => positiveAreaCellSum (signedRadical k) a U V) atTop
      (𝓝 (positiveAreaCellSum (score (restrictedMark P)) a U V)) := by
  have h : Tendsto signedRadical atTop (𝓝 (score (restrictedMark P))) :=
    tendsto_pi_nhds.mpr (signed_rate P)
  have hcont : Continuous (fun f : ℕ → ℝ => positiveAreaCellSum f a U V) := by
    unfold positiveAreaCellSum
    fun_prop
  exact (hcont.tendsto _).comp h

theorem signed_integral_tendsto (P : PlaceChoices) {a U V : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hUV : U ≤ V) :
    Tendsto (fun k : ℕ => positiveAreaCellSum (signedRadical k) a U V) atTop
      (𝓝 (∫ u in Set.Icc U V,
        max (logWindow (fun p => if p.Prime then restrictedMark P p else 0) a u) 0)) := by
  rw [← positiveAreaCellSum_eq_integral _ ha hU hUV]
  have he : score (restrictedMark P) =
      fun m => ∑ p ∈ cellIndices m, if p.Prime then restrictedMark P p else 0 := by
    funext m
    rw [score, shell, Finset.sum_filter]
  rw [← he]
  exact signed_area_tendsto P a U V

/-- A strict threshold at one specified window is equivalent to the
eventual radical bound with some fixed positive margin at that window. -/
theorem signed_area_lt_iff (P : PlaceChoices) (a U V C : ℝ) :
    positiveAreaCellSum (score (restrictedMark P)) a U V < C ↔
      ∃ D < C, ∀ᶠ k : ℕ in atTop, positiveAreaCellSum (signedRadical k) a U V < D := by
  have h := signed_area_tendsto P a U V
  constructor
  · intro lt
    obtain ⟨D,hD,hDC⟩ := exists_between lt
    exact ⟨D,hDC,h.eventually (eventually_lt_nhds hD)⟩
  · rintro ⟨D,hD,he⟩
    exact (le_of_tendsto h (he.mono fun _ hx => hx.le)).trans_lt hD

def StrictCofinalArea (f : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    positiveAreaCellSum f (1/2) U ((1+δ)*U) < Real.exp (κ*U)

def CofinalRadicalArea : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    ∀ᶠ k : ℕ in atTop,
      positiveAreaCellSum (signedRadical k) (1/2) U ((1+δ)*U) < Real.exp (κ*U)

theorem cofinal_iff_strict (f : ℕ → ℝ) : CofinalPositiveCellArea f ↔ StrictCofinalArea f := by
  constructor
  · intro h κ hk hk'
    obtain ⟨δ,hd,hw⟩ := h (κ/2) (by positivity) (by linarith)
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,ht,hU,hf⟩ := hw (max t 1)
    have hu : 0 < U := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    exact ⟨U,(le_max_left _ _).trans ht,hU,hf.trans_lt
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hu))⟩
  · intro h κ hk hk'
    obtain ⟨δ,hd,hw⟩ := h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,ht,hU,hf⟩ := hw t
    exact ⟨U,ht,hU,hf.le⟩

theorem cofinal_area_iff_radical (P : PlaceChoices) :
    CofinalPositiveCellArea (score (restrictedMark P)) ↔ CofinalRadicalArea := by
  constructor
  · intro h κ hk hk'
    obtain ⟨δ,hd,hw⟩ := (cofinal_iff_strict _).mp h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,ht,hU,hf⟩ := hw t
    exact ⟨U,ht,hU,(signed_area_tendsto P _ _ _).eventually (eventually_lt_nhds hf)⟩
  · intro h κ hk hk'
    obtain ⟨δ,hd,hw⟩ := h κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,ht,hU,hf⟩ := hw t
    exact ⟨U,ht,hU,le_of_tendsto (signed_area_tendsto P _ _ _) (hf.mono fun _ hx => hx.le)⟩

theorem strict_area_iff_radical (P : PlaceChoices) :
    StrictCofinalArea (score (restrictedMark P)) ↔ CofinalRadicalArea :=
  (cofinal_iff_strict _).symm.trans (cofinal_area_iff_radical P)

end
end FieldTarget.PowerRadical

#print axioms FieldTarget.PowerRadical.signed_rate
#print axioms FieldTarget.PowerRadical.signed_area_tendsto
#print axioms FieldTarget.PowerRadical.signed_integral_tendsto
#print axioms FieldTarget.PowerRadical.signed_area_lt_iff
#print axioms FieldTarget.PowerRadical.cofinal_iff_strict
#print axioms FieldTarget.PowerRadical.cofinal_area_iff_radical
#print axioms FieldTarget.PowerRadical.strict_area_iff_radical
