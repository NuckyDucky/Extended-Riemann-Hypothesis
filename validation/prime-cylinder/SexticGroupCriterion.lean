import SexticPrimeNTuples

namespace PrimeHorn.Triples
noncomputable section
open Set Filter Finset MeasureTheory FieldTarget
open SuperZetaResearch.LiuComparison SuperZeta.CylinderWindowStability
open ArtinPrimitiveRootsConjecture

/-- Across the entire window, the omitted primes with nonzero weight all
have one sign. The choice of sign can depend on the window. -/
def OneSignOutside (P : PlaceChoices) (s : Finset ℕ) (U V : ℝ) : Prop :=
  (∀ p : ℕ, Real.exp U/2 ≤ (p:ℝ) → (p:ℝ) < Real.exp V → p ∉ s →
    0 ≤ signedPrimeCoefficient P p) ∨
  (∀ p : ℕ, Real.exp U/2 ≤ (p:ℝ) → (p:ℝ) < Real.exp V → p ∉ s →
    signedPrimeCoefficient P p ≤ 0)

theorem remaining_zero_of_signed_weights (F : ℕ → ℝ) (δ U : ℝ)
    (one : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ p : ℕ,
      Real.exp U/2 ≤ (p:ℝ) → (p:ℝ) < Real.exp ((1+δ)*U) →
      0 ≤ e*(discriminant23PrimeLogWeight p-logStep F p)) :
    remainingVolume F δ U = 0 := by
  let V := (1+δ)*U
  let N := ⌊Real.exp V⌋₊+1
  let b := fun p => discriminant23PrimeLogWeight p-logStep F p
  let f := score (range N) b
  have used {u : ℝ} (hu : u ∈ Ioc U V) {p : ℕ} (hp : u ∈ support p) :
      Real.exp U/2 ≤ (p:ℝ) ∧ (p:ℝ) < Real.exp V := by
    have pn : p ≠ 0 := by
      rintro rfl; obtain ⟨hl,hr⟩ := hp; simp at hl hr; linarith
    have pp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero pn)
    have hl := (Real.log_lt_iff_lt_exp pp).mp hp.1
    have hr := (Real.le_log_iff_exp_le (show 0 < 2*(p:ℝ) by positivity)).mp hp.2
    exact ⟨by linarith [Real.exp_le_exp.mpr hu.1.le],hl.trans_le (Real.exp_le_exp.mpr hu.2)⟩
  obtain ⟨e,esign,heck⟩ := one
  have signAt (u : ℝ) (hu : u ∈ Ioc U V) :
      0 ≤ e*f u := by
    change 0 ≤ e*((∑ p ∈ (range N).filter (fun p => u ∈ support p), b p) * _)
    rw [← mul_assoc,mul_sum]
    apply mul_nonneg _ (Real.exp_pos _).le
    apply sum_nonneg
    intro p hp
    obtain ⟨hl,hr⟩ := used hu (mem_filter.mp hp).2
    exact heck p hl hr
  have vanishes (g : ℝ → ℝ) (hn : ∀ u ∈ Ioc U V, g u ≤ 0) :
      (∫ u in Ioc U V, max (g u) 0) = 0 := by
    calc _ = ∫ _u in Ioc U V, (0:ℝ) := by
           apply setIntegral_congr_fun measurableSet_Ioc
           exact fun u hu => max_eq_right (hn u hu)
         _ = 0 := by simp
  change min (∫ u in Ioc U V, max (f u) 0) (∫ u in Ioc U V, max (-f u) 0) = 0
  rcases esign with rfl | rfl
  · rw [vanishes (fun u => -f u) (fun u hu => by simpa using signAt u hu),min_eq_right]
    exact integral_nonneg (fun u => le_max_right _ _)
  · rw [vanishes f (fun u hu => by simpa using signAt u hu),min_eq_left]
    exact integral_nonneg (fun u => le_max_right _ _)

theorem one_sign_remaining_zero (P : PlaceChoices) (s : Finset ℕ) (δ U : ℝ)
    (one : OneSignOutside P s U ((1+δ)*U)) :
    remainingVolume (groupPrefix P s) δ U = 0 := by
  apply remaining_zero_of_signed_weights
  have pass (e : ℝ) (h : ∀ p : ℕ, Real.exp U/2 ≤ (p:ℝ) → (p:ℝ) < Real.exp ((1+δ)*U) →
      p ∉ s → 0 ≤ e*signedPrimeCoefficient P p) (p : ℕ) (hl : Real.exp U/2 ≤ (p:ℝ))
      (hr : (p:ℝ) < Real.exp ((1+δ)*U)) :
      0 ≤ e*(discriminant23PrimeLogWeight p-logStep (groupPrefix P s) p) := by
    rw [remaining_actual_weight]
    by_cases ps : p ∈ s
    · simp [ps]
    · rw [ite_eq_right ps,← signedPrimeCoefficient_mul_log P,← mul_assoc]
      exact mul_nonneg (h p hl hr ps) (Real.log_natCast_nonneg _)
  rcases one with h | h
  · exact ⟨1,Or.inl rfl,pass 1 (by simpa using h)⟩
  · exact ⟨-1,Or.inr rfl,pass (-1) (by simpa using h)⟩

theorem actual_volume_of_group_range (P : PlaceChoices) (s : Finset ℕ) (lo hi : ℝ)
    (band : ∀ n, lo ≤ groupPrefix P s n ∧ groupPrefix P s n ≤ hi)
    (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U) (one : OneSignOutside P s U ((1+δ)*U)) :
    sexticSmallerDiskVolume δ U ≤ 4*(hi-lo)*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  have gap := group_volume_oscillation P s lo hi band δ U hd hU
  rw [one_sign_remaining_zero P s δ U one,zero_sub,abs_neg] at gap
  exact (le_abs_self _).trans gap

/-- Every selected group uses actual prime coefficients. Its prefix range
may grow slightly faster than the square root of the lower cutoff. -/
def CofinalGroupRanges (P : PlaceChoices) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    ∃ (s : Finset ℕ) (lo hi : ℝ), (∀ n, lo ≤ groupPrefix P s n ∧ groupPrefix P s n ≤ hi) ∧
      OneSignOutside P s U ((1+δ)*U) ∧ hi-lo ≤ Real.exp ((1/2+ε)*U)

private theorem absorb_linear {a : ℝ} (ha : 0 < a) :
    ∀ᶠ U : ℝ in atTop, 4*(U+2) ≤ Real.exp (a*U) := by
  have h₁ : Tendsto (fun U : ℝ => U*Real.exp (-a*U)) atTop (nhds 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have h₀ : Tendsto (fun U : ℝ => Real.exp (-a*U)) atTop (nhds 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have h := (h₁.add (h₀.const_mul 2)).const_mul 4
  have he : Tendsto (fun U : ℝ => (4*(U+2))*Real.exp (-a*U)) atTop (nhds 0) := by
    convert h using 1
    · funext U; ring
    · norm_num
  filter_upwards [he.eventually_lt_const (by norm_num : (0:ℝ)<1)] with U hU
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv] at hU
  simpa using ((div_lt_iff₀ (Real.exp_pos _)).mp hU).le

theorem sexticRH_of_group_ranges (P : PlaceChoices) (h : CofinalGroupRanges P) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply sextic_rh_of_cofinal_volumes ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
  intro κ hk hk'
  have hk2 : 0 < κ/2 := by linarith
  obtain ⟨δ,hd,good⟩ := h (κ/2) hk2 (by linarith)
  obtain ⟨start,hstart⟩ := eventually_atTop.1 (absorb_linear hk2)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hu,s,lo,hi,band,one,hspan⟩ := good (max (max t start) 0)
  have hU := (le_max_right (max t start) _).trans hu
  have h₁ := (le_max_left (max t start) _).trans hu
  have hsmall := hstart U ((le_max_right t _).trans h₁)
  refine ⟨U,(le_max_left t _).trans h₁,?_⟩
  calc _ ≤ 4*(hi-lo)*(U+2)*Real.exp (-(1/2:ℝ)*U) :=
          actual_volume_of_group_range P s lo hi band δ U hd.le hU one
       _ ≤ (4*(U+2))*(Real.exp ((1/2+κ/2)*U)*Real.exp (-(1/2:ℝ)*U)) := by
          have he := mul_le_mul_of_nonneg_right hspan
            (show 0 ≤ (4*(U+2))*Real.exp (-(1/2:ℝ)*U) by positivity)
          linarith only [he]
       _ = (4*(U+2))*Real.exp ((κ/2)*U) := by rw [← Real.exp_add]; congr 2; ring
       _ ≤ Real.exp ((κ/2)*U)*Real.exp ((κ/2)*U) := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- One off-line sextic zero forces every selection leaving only one sign
to have a large count excursion, on every sufficiently late window. -/
theorem off_line_forces_group_range (P : PlaceChoices) (hoff : ¬DedekindZetaRH Discriminant23GaloisField) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ δ > 0, ∃ t : ℝ, ∀ U ≥ t,
      ∀ (s : Finset ℕ) (lo hi : ℝ), (∀ n, lo ≤ groupPrefix P s n ∧ groupPrefix P s n ≤ hi) →
        OneSignOutside P s U ((1+δ)*U) → Real.exp ((1/2+ε)*U) < hi-lo := by
  classical
  have bad : ¬ CofinalGroupRanges P := fun h => hoff (sexticRH_of_group_ranges P h)
  unfold CofinalGroupRanges at bad
  push Not at bad
  exact bad

end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.one_sign_remaining_zero
#print axioms PrimeHorn.Triples.actual_volume_of_group_range
#print axioms PrimeHorn.Triples.sexticRH_of_group_ranges
#print axioms PrimeHorn.Triples.off_line_forces_group_range
