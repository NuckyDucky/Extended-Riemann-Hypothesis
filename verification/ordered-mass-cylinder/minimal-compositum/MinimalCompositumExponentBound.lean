import MinimalCompositumCofinalBound

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset Filter
open scoped Classical
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea
open private rate_le_iff rate_range from MinimalCompositumClosedWindows

noncomputable section

/-- Elementary upper bound from the sizes of the primes in the actual numerator. -/
theorem log_ratio_le_cell_length {m : ℕ} (hm : 1 ≤ m) :
    Real.log (max 1 (cellPrimeProductRatio m)) ≤ ((m:ℝ)+1)*Real.log m := by
  let lower := completelySplitPrimesInCell CommutatorField m
  let r := lower.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely Upper p)
  let s := lower.filter (rationalPrimeSplitsCompletely Upper)
  have properties {p : ℕ} (hp : p ∈ lower) : 1 ≤ p ∧ p ≤ m := by
    have hpr := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨hpr.2.one_le, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hpr.1).1)⟩
  have primes {p : ℕ} (hp : p ∈ r) := properties (p := p) (mem_filter.mp hp).1
  have hr : (1:ℝ) ≤ ∏ p ∈ r, (p:ℝ) := one_le_prod₀ fun p hp ↦ by exact_mod_cast (primes hp).1
  have hs : (1:ℝ) ≤ ∏ p ∈ s, (p:ℝ) := one_le_prod₀ fun p hp ↦ by exact_mod_cast (properties (p := p) (mem_filter.mp hp).1).1
  have hq : max 1 (cellPrimeProductRatio m) ≤ ∏ p ∈ r, (p:ℝ) :=
    max_le hr (div_le_self (zero_le_one.trans hr) (one_le_pow₀ hs))
  have hsub : r ⊆ range (m+1) := fun p hp ↦ mem_range.mpr (Nat.lt_succ_of_le (primes hp).2)
  have hcard : r.card ≤ m+1 := (card_le_card hsub).trans_eq (card_range _)
  calc Real.log (max 1 (cellPrimeProductRatio m)) ≤ Real.log (∏ p ∈ r, (p:ℝ)) :=
         Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hq
       _ = ∑ p ∈ r, Real.log (p:ℝ) := Real.log_prod fun p hp ↦ (Nat.cast_pos.mpr (primes hp).1).ne'
       _ ≤ ∑ _p ∈ r, Real.log (m:ℝ) := sum_le_sum fun p hp ↦
         Real.log_le_log (Nat.cast_pos.mpr (primes hp).1) (Nat.cast_le.mpr (primes hp).2)
       _ = (r.card:ℝ) * Real.log m := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast hm))

/-- Any fixed one-sided power saving for the actual ratio subtracts directly from the
exponential area growth above the square-root line. -/
theorem cofinalExponent_le_of_ratio_growth {ε C : ℝ} {M : ℕ}
    (he : 0 < ε) (he1 : ε < 1) (hc : 0 ≤ C)
    (h : ∀ m ≥ M, Real.log (max 1 (cellPrimeProductRatio m)) ≤
      C * Real.exp ((1/2+ε)*Real.log (m:ℝ))) : cofinalPrimeAreaExponent ≤ ε := by
  by_contra! hbad
  let a := min ((cofinalPrimeAreaExponent+ε)/2) ((1+ε)/2)
  have hea : ε < a := lt_min (by linarith) (by linarith)
  have haq : a < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hal : a < cofinalPrimeAreaExponent := (min_le_left _ _).trans_lt (by linarith)
  let δ := (a-ε)/(2*ε)
  have hd : 0 < δ := div_pos (sub_pos.mpr hea) (by linarith)
  have hgap : 0 < a-ε*(1+δ) := by
    dsimp [δ]
    field_simp
    nlinarith only [mul_pos he (sub_pos.mpr hea),he]
  let K := max 1 (8*C/ε)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have freq : ∃ᶠ U in atTop, windowLogRate δ U ≤ a := by
    apply frequently_atTop.mpr
    intro t
    let U := max (max t 1) (max (Real.log ((M:ℝ)+47)) (Real.log K / (a-ε*(1+δ))))
    have hu : 1 ≤ U := (le_max_right _ _).trans (le_max_left _ _)
    have h0 := zero_le_one.trans hu
    have hstart := (Real.log_le_iff_le_exp (by positivity : 0 < (M:ℝ)+47)).mp
      ((le_max_left _ _).trans (le_max_right _ _) : Real.log ((M:ℝ)+47) ≤ U)
    have hcoef : 8*C/ε ≤ Real.exp ((a-ε*(1+δ))*U) := by
      apply (le_max_right _ _ : 8*C/ε ≤ K).trans
      apply (Real.log_le_iff_le_exp hK).mp
      simpa only [mul_comm U] using (div_le_iff₀ hgap).mp
        ((le_max_right _ _).trans (le_max_right _ _) : Real.log K/(a-ε*(1+δ)) ≤ U)
    have huv : U ≤ (1+δ)*U := by nlinarith only [mul_nonneg hd.le h0]
    have bound := closedPrimeArea_le_of_ratio_bound he hc h0 huv hstart h
    refine ⟨U,(le_max_left _ _).trans (le_max_left _ _),(rate_le_iff δ hu (he.trans hea).le haq).2 ?_⟩
    calc _ ≤ (8*C/ε)*Real.exp (ε*((1+δ)*U)) := bound.trans
           (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (by positivity))
         _ ≤ Real.exp ((a-ε*(1+δ))*U)*Real.exp (ε*((1+δ)*U)) :=
           mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ha := liminf_le_of_frequently_le freq (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun U ↦ (rate_range δ U).1))
  have hlow (d : Set.Ioi (0:ℝ)) : 0 ≤ liminf (windowLogRate d.1) atTop :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun U ↦ (rate_range d.1 U).2)
      (Eventually.of_forall fun U ↦ (rate_range d.1 U).1)
  have hle : cofinalPrimeAreaExponent ≤ liminf (windowLogRate δ) atTop :=
    csInf_le ⟨0,fun _ ⟨d,hd'⟩ ↦ hd' ▸ hlow d⟩ ⟨⟨δ,hd⟩,rfl⟩
  exact hal.not_ge (hle.trans ha)

theorem cofinalPrimeAreaExponent_nonneg : 0 ≤ cofinalPrimeAreaExponent := by
  apply le_csInf
  · exact ⟨_,⟨⟨1, Set.mem_Ioi.mpr (show (0:ℝ) < 1 by norm_num)⟩,rfl⟩⟩
  · rintro _ ⟨δ,rfl⟩
    exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun U ↦ (rate_range δ.1 U).2)
      (Eventually.of_forall fun U ↦ (rate_range δ.1 U).1)

/-- An unconditional estimate for the exact restricted-tower exponent. -/
theorem cofinalPrimeAreaExponent_le_half : cofinalPrimeAreaExponent ≤ 1/2 := by
  by_contra! hbad
  let ε := min ((cofinalPrimeAreaExponent+1/2)/2) (3/4)
  have he : 1/2 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεq : ε < cofinalPrimeAreaExponent := (min_le_left _ _).trans_lt (by linarith)
  let s := ε-1/2
  have hs : 0 < s := sub_pos.mpr he
  apply hεq.not_ge
  apply cofinalExponent_le_of_ratio_growth (M := 1) (C := 2/s) (by linarith) hε1 (by positivity)
  intro m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_nonneg hm'
  have hlogbound : Real.log (m:ℝ) ≤ Real.exp (s*Real.log m)/s := by
    apply (le_div_iff₀ hs).mpr
    linarith only [Real.add_one_le_exp (s*Real.log m), mul_comm s (Real.log m)]
  calc _ ≤ ((m:ℝ)+1)*Real.log m := log_ratio_le_cell_length hm
       _ ≤ (2*(m:ℝ))*(Real.exp (s*Real.log m)/s) :=
         mul_le_mul (by linarith) hlogbound hlog (by positivity)
       _ = (2/s)*Real.exp ((1/2+ε)*Real.log m) := by
         have expo : (1/2+ε)*Real.log (m:ℝ) = Real.log m + s*Real.log m := by dsimp [s]; ring
         rw [expo, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hm')]
         ring

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.log_ratio_le_cell_length
#print axioms FieldTarget.MinimalCompositum.cofinalExponent_le_of_ratio_growth
#print axioms FieldTarget.MinimalCompositum.cofinalPrimeAreaExponent_nonneg
#print axioms FieldTarget.MinimalCompositum.cofinalPrimeAreaExponent_le_half
