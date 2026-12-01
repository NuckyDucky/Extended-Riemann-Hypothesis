import PrimeHornOutsideIn

/-! Bound a signed disk stack from visits to the opposite side. Only
primes entering or leaving between the visit and the cutoff are charged. -/
namespace PrimeHorn
open FieldTarget Finset MeasureTheory Set SuperZetaResearch.LiuComparison
open private exactTrace_eq_pulses from PrimeHornSexticWindow
noncomputable section

def signedChoice (positive : Bool) (x : ℝ) := if positive then x else -x

def shellTerm (positive : Bool) (places : PlaceChoices) (p : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) then
    signedChoice positive (pathLogWeight (paintedPath (sexticStep places)) p) else 0

def shellSum (positive : Bool) (places : PlaceChoices) (N : ℕ) (u : ℝ) :=
  ∑ p ∈ range N, shellTerm positive places p u

/-- A prime active at both cutoffs or neither contributes exactly zero.
For an entry this charges the positive part of its oriented weight, and
for an exit the positive part of the opposite weight. -/
def changeGain (positive : Bool) (places : PlaceChoices) (N : ℕ) (v u : ℝ) :=
  ∑ p ∈ range N, max (shellTerm positive places p u - shellTerm positive places p v) 0

theorem shellSum_reading (positive : Bool) (places : PlaceChoices) {N : ℕ} {u : ℝ}
    (hN : Real.exp u < (N : ℝ)) :
    signedChoice positive (exactTraceReading u) =
      shellSum positive places N u * Real.exp (-(1/2 : ℝ)*u) := by
  rw [exactTrace_eq_pulses (b := u) le_rfl hN]
  unfold shellSum
  rw [Finset.sum_mul]
  cases positive <;> simp only [signedChoice, Bool.false_eq_true, ↓reduceIte]
  · rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : u ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) <;>
      simp [primePulse, shellTerm, h, sextic_path_weight, signedChoice]
  · apply sum_congr rfl
    intro p _
    by_cases h : u ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) <;>
      simp [primePulse, shellTerm, h, sextic_path_weight, signedChoice]

theorem rise_le_changeGain (positive : Bool) (places : PlaceChoices) (N : ℕ) (v u : ℝ) :
    shellSum positive places N u - shellSum positive places N v ≤ changeGain positive places N v u := by
  unfold shellSum changeGain
  rw [← Finset.sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

/-- The event gain is an exact ceiling. The shortfall from it is the
weight of the changes in the adverse direction at these same cutoffs. -/
theorem displacement_eq_gains (positive : Bool) (places : PlaceChoices) (N : ℕ) (v u : ℝ) :
    shellSum positive places N u - shellSum positive places N v =
      changeGain positive places N v u - changeGain positive places N u v := by
  unfold shellSum changeGain
  simp only [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rcases le_total (shellTerm positive places p v) (shellTerm positive places p u) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_sub, neg_sub]

/-- Only primes whose signed contribution increased can pay for a rise.
Each is charged at most twice the logarithm of the upper raw cutoff. -/
def gainingPrimes (positive : Bool) (places : PlaceChoices) (N : ℕ) (v u : ℝ) :=
  (range N).filter fun p => shellTerm positive places p v < shellTerm positive places p u

private theorem standardTrace_abs_le_two : ∀ s : Equiv.Perm (Fin 3), |s3StandardTrace s| ≤ 2 := by
  decide +kernel

theorem changeGain_le_prime_count (positive : Bool) (places : PlaceChoices) (N : ℕ)
    {v u : ℝ} (hvu : v ≤ u) :
    changeGain positive places N v u ≤ (gainingPrimes positive places N v u).card * (2*u) := by
  let S := gainingPrimes positive places N v u
  have hsum : changeGain positive places N v u =
      ∑ p ∈ S, (shellTerm positive places p u - shellTerm positive places p v) := by
    unfold changeGain
    dsimp [S, gainingPrimes]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro p _
    split_ifs with h
    · exact max_eq_left (sub_nonneg.mpr h.le)
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
  rw [hsum]
  calc
    _ ≤ ∑ _p ∈ S, 2*u := by
      apply sum_le_sum
      intro p hp
      have hg := (Finset.mem_filter.mp hp).2
      let weight := signedChoice positive (pathLogWeight (paintedPath (sexticStep places)) p)
      have hh : |weight| ≤ 2 * Real.log p := by
        have hs := standardTrace_abs_le_two (sexticStep places p)
        have hreal : |(s3StandardTrace (sexticStep places p) : ℝ)| ≤ 2 := by exact_mod_cast hs
        have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        unfold weight signedChoice pathLogWeight
        split_ifs <;> simp only [readStep_on_path, abs_neg, abs_mul, abs_of_nonneg hl, abs_zero] <;>
          first | exact mul_le_mul_of_nonneg_right hreal hl | positivity
      unfold shellTerm at hg ⊢
      by_cases hU : u ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) <;>
        by_cases hV : v ∈ Ioc (Real.log p) (Real.log (2*(p : ℝ))) <;>
        simp only [hU, hV, ↓reduceIte, sub_zero, zero_sub, lt_self_iff_false] at hg ⊢
      · exact ((le_abs_self weight).trans hh).trans (by linarith only [hU.1])
      · exact ((neg_le_abs weight).trans hh).trans (by linarith only [hV.1,hvu])
    _ = _ := by simp [S,nsmul_eq_mul]

/-- The opposite-side visit may depend on the cutoff. An entry/exit
budget bounds one entire disk stack, including contributions at joins. -/
theorem smaller_volume_le_of_crossing_gain (positive : Bool) (places : PlaceChoices)
    {N : ℕ} {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hN : Real.exp b < (N : ℝ))
    (hVisits : ∀ u ∈ Ioc a b, ∃ v ≤ u, signedChoice positive (exactTraceReading v) ≤ 0 ∧
      changeGain positive places N v u * Real.exp (-(1/2 : ℝ)*u) ≤ M) :
    min (posBlock a b) (negBlock a b) ≤ (b-a)*M := by
  let g (u : ℝ) := signedChoice positive (exactTraceReading u)
  have hg : Measurable g := by cases positive <;>
    simp [g, signedChoice, sextic_reading_measurable]
  have hAbs (u : ℝ) : |g u| = |exactTraceReading u| := by cases positive <;> simp [g,signedChoice]
  have point (u : ℝ) (hu : u ∈ Ioc a b) : max (g u) 0 ≤ M := by
    obtain ⟨v,hvu,hv,hgN⟩ := hVisits u hu
    have hU := (Real.exp_le_exp.mpr hu.2).trans_lt hN
    have hV := (Real.exp_le_exp.mpr hvu).trans_lt hU
    rw [shellSum_reading positive places hV] at hv
    have hx : shellSum positive places N v ≤ 0 :=
      nonpos_of_mul_nonpos_left hv (Real.exp_pos _)
    have rise := rise_le_changeGain positive places N v u
    have ht : shellSum positive places N u ≤ changeGain positive places N v u := by linarith only [rise,hx]
    exact max_le (by
      change signedChoice positive (exactTraceReading u) ≤ M
      rw [shellSum_reading positive places hU]
      exact (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans hgN) hM
  have hSide : min (posBlock a b) (negBlock a b) ≤
      ∫ u in Ioc a b, max (g u) 0 := by
    cases positive
    · apply (min_le_right (posBlock a b) (negBlock a b)).trans_eq
      rw [negBlock, signed_disk_volume_eq (g := fun u => -exactTraceReading u) sextic_reading_measurable.neg,
        integral_Icc_eq_integral_Ioc]
      rfl
    · apply (min_le_left (posBlock a b) (negBlock a b)).trans_eq
      rw [posBlock, signed_disk_volume_eq sextic_reading_measurable, integral_Icc_eq_integral_Ioc]
      rfl
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc a b) :=
    (continuous_const.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  calc
    _ ≤ _ := hSide
    _ ≤ ∫ _u in Ioc a b, M := setIntegral_mono_on (sextic_side_integrable hg hAbs ha)
      hconst measurableSet_Ioc point
    _ = _ := by simp [Measure.real, Real.volume_Ioc, sub_nonneg.mpr hab]

/-- The prime-entry criterion may select its sign and visits independently
on each late window, while δ stays fixed. -/
theorem cofinal_volumes_of_crossing_gains (places : PlaceChoices)
    (h : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
      ∃ (positive : Bool) (N : ℕ) (M : ℝ), 0 ≤ U ∧ 0 ≤ M ∧ Real.exp ((1+δ)*U) < (N : ℝ) ∧
        δ*U*M ≤ Real.exp (κ*U) ∧
        ∀ u ∈ Ioc U ((1+δ)*U), ∃ v ≤ u, signedChoice positive (exactTraceReading v) ≤ 0 ∧
          changeGain positive places N v u * Real.exp (-(1/2 : ℝ)*u) ≤ M) : CofinalSexticVolumes := by
  intro κ hκ hκ1
  obtain ⟨δ,hδ,h⟩ := h κ hκ hκ1
  refine ⟨δ,hδ,fun U₀ => ?_⟩
  obtain ⟨U,hU,positive,N,M,ha,hM,hN,hbudget,hVisits⟩ := h U₀
  refine ⟨U,hU,?_⟩
  have he : (1+δ)*U - U = δ*U := by ring
  have hab : U ≤ (1+δ)*U := by linarith only [he,mul_nonneg hδ.le ha]
  exact (smaller_volume_le_of_crossing_gain positive places ha hab hM hN hVisits).trans (by rwa [he])

/-- A zero demands a witness for each choice of sign. At that cutoff
every earlier opposite-side visit has more event gain than the stated
ceiling, or there is no such visit. -/
theorem zero_forces_crossing_gain_witness (places : PlaceChoices) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ) {w : ℂ}
    (hw : 1/2+κ < w.re) (hz : discriminant23CharacterFold w = 0) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∀ (positive : Bool) (N : ℕ),
      Real.exp ((1+δ)*U) < (N : ℝ) → ∃ u ∈ Ioc U ((1+δ)*U), ∀ v ≤ u,
        signedChoice positive (exactTraceReading v) ≤ 0 →
        Real.exp (κ*U)/(δ*U) < changeGain positive places N v u * Real.exp (-(1/2 : ℝ)*u) := by
  obtain ⟨M,hM⟩ := discriminant23_offline_zero_forces_both_prime_areas hκ hκ1 hδ hw hz
  refine ⟨max M 1, fun U hU positive N hN => ?_⟩
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hU)
  have hd := mul_pos hδ hu
  have he : (1+δ)*U-U = δ*U := by ring
  have hab : U ≤ (1+δ)*U := by linarith only [he, hd]
  have big := hM U ((le_max_left M 1).trans hU)
  rw [← sextic_smaller_volume_eq_prime_area] at big
  change Real.exp (κ*U) < min (posBlock U ((1+δ)*U)) (negBlock U ((1+δ)*U)) at big
  by_contra! visits
  have bound := smaller_volume_le_of_crossing_gain positive places hu.le hab
    (div_nonneg (Real.exp_pos _).le hd.le) hN visits
  rw [he, mul_div_cancel₀ _ hd.ne'] at bound
  exact (not_lt_of_ge bound) big

end
end PrimeHorn

#print axioms PrimeHorn.shellSum_reading
#print axioms PrimeHorn.rise_le_changeGain
#print axioms PrimeHorn.displacement_eq_gains
#print axioms PrimeHorn.changeGain_le_prime_count
#print axioms PrimeHorn.smaller_volume_le_of_crossing_gain
#print axioms PrimeHorn.cofinal_volumes_of_crossing_gains
#print axioms PrimeHorn.zero_forces_crossing_gain_witness
