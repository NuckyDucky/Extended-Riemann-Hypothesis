import TraceProjection
import ChannelDyadic

namespace CylinderBand.Twelve
open PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open FieldTarget.PrimePairs FieldTarget.PrimePairs.ClassReadout
open scoped Classical
noncomputable section

/-- The cutoff by height and the cylinder cutoff give the same marked prefix
at every ordinate used in the dyadic window. -/
theorem scalarPrefix_eq_dyadicHead (P : PlaceChoices) {T V x : ℝ}
    (hx : x ≤ V) (hV : V ≤ 2*T) :
    scalarPrefix P (cutoff T) x =
      ChannelDyadic.head (ChannelDyadic.sample V)
        (fun p => ((p:ℝ)-1)/(p:ℝ)^2 * restrictedMark P p) x := by
  rw [scalarPrefix, ChannelDyadic.head, ← Finset.sum_filter]
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp', hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hprime, _, _⟩ := Finset.mem_filter.mp hp'
    have hle : (p : ℝ) ≤ exp V := (log_le_iff_le_exp (Nat.cast_pos.mpr hprime.pos)).mp (hl.trans hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)), hprime⟩, hl⟩
  · intro p hp hnot
    obtain ⟨hp', hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hbound, hprime⟩ := Finset.mem_filter.mp hp'
    by_cases hm : p % 12 = 1
    · exfalso
      apply hnot
      have hcut : p ≤ cutoff T :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hbound)).trans (Nat.floor_mono (exp_le_exp.mpr hV))
      have h23 : p ≠ 23 := by
        intro he
        subst p
        norm_num at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, hcut⟩, hprime, h23, Or.inl hm⟩, hl⟩
    · simp only [restrictedMark, ite_eq_right hm, mul_zero]

private theorem scalarEnergy_integrableOn (P : PlaceChoices) (N : ℕ) (a b z : ℝ) :
    IntegrableOn (fun x => exp x * (scalarPrefix P N x-z)^2) (Icc a b) := by
  let v (p : ℕ) := ((p:ℝ)-1)/(p:ℝ)^2 * restrictedMark P p
  have hprefix (x : ℝ) : scalarPrefix P N x = ChannelDyadic.head (sample N) v x := by
    simp only [scalarPrefix, ChannelDyadic.head, cut, ite_true, Finset.sum_filter, v]
  simp_rw [hprefix]
  let S := sample N
  let C := (∑ p ∈ S, |v p|) + |z|
  have hc : IntegrableOn (fun _ : ℝ => exp b * C^2) (Icc a b) :=
    continuous_const.integrableOn_Icc
  refine hc.mono'
    (continuous_exp.measurable.mul
      (((ChannelDyadic.head_measurable S v).sub measurable_const).pow_const (2:ℕ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have hbound : |ChannelDyadic.head S v x - z| ≤ C := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by
      simpa only [C, abs_neg] using add_le_add_left (ChannelDyadic.head_abs_le S v x) |z|)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ exp x * _^2)]
  apply mul_le_mul (exp_le_exp.mpr hx.2) _ (sq_nonneg _) (exp_nonneg _)
  calc
    _ = |ChannelDyadic.head S v x-z|^2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hbound 2

/-- Transfer the exact signed prefix to the dyadic interval by restricting the
integral of its nonnegative squared residual. -/
theorem dyadicHead_integral_le_scalarPrefix (P : PlaceChoices) {T a b U V : ℝ}
    (ha : a ≤ U-log 2) (hb : V ≤ b) (hT : b ≤ 2*T) (z : ℝ) :
    (∫ x in Icc (U-log 2) V, exp x *
      (ChannelDyadic.head (ChannelDyadic.sample V)
        (fun p => ((p:ℝ)-1)/(p:ℝ)^2 * restrictedMark P p) x - z)^2) ≤
      ∫ x in Icc a b, exp x * (scalarPrefix P (cutoff T) x-z)^2 := by
  rw [setIntegral_congr_fun (g := fun x => exp x * (scalarPrefix P (cutoff T) x-z)^2)
    measurableSet_Icc (fun x hx => by
      simp only [scalarPrefix_eq_dyadicHead P hx.2 (hb.trans hT)])]
  exact setIntegral_mono_set (scalarEnergy_integrableOn P (cutoff T) a b z)
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ (Icc_subset_Icc ha hb))

/-- The dyadic prefix with the original positive exponential integration weight. -/
def DyadicHeadBudget (P : PlaceChoices) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ d > 0, ∀ t : ℝ, ∃ U ≥ t, ∃ z : ℝ,
    let V := (1+d)*U
    (∫ x in Icc (U-log 2) V, exp x *
      (ChannelDyadic.head (ChannelDyadic.sample V)
        (fun p => ((p:ℝ)-1)/(p:ℝ)^2 * restrictedMark P p) x-z)^2) ≤ exp (κ*U)

theorem cofinal_dyadicHead_of_tracePower (P : PlaceChoices)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/1000 → ∀ t : ℝ, ∃ T ≥ t,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+1
      (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤ exp (2*δ*T)) :
    DyadicHeadBudget P := by
  intro κ hk hk'
  let δ := κ/1000
  let d := δ/10000
  have hd : 0 < δ := div_pos hk (by norm_num)
  have hd' : δ < 1/1000 := by dsimp [δ]; linarith
  have hd₀ : 0 < d := div_pos hd (by norm_num)
  have hevent : ∀ᶠ T : ℝ in atTop,
      (1 ≤ T ∧ 0 ≤ radius T δ ∧ 9/10*T ≤ T-2*radius T δ ∧
        T+2*radius T δ+1 ≤ 11/10*T) ∧
      4*T^2*exp (-(13/50*T)) ≤ 1 ∧
      18432*T ≤ exp (κ/2*T) ∧ log 2 ≤ d*T ∧ 33 ≤ exp (κ/2*T) := by
    filter_upwards [geometry (l:=1) hd hd', eventual_unit,
      TertiaryWindow.linear_absorption 18432 κ (by norm_num) hk,
      eventually_ge_atTop (log 2 / d), eventually_ge_atTop (64/κ)]
      with T hgeo htail hlinear hlog hexp
    exact ⟨hgeo, htail, by linarith only [hlinear], (div_le_iff₀ hd₀).mp hlog |>.trans_eq (mul_comm _ _),
      by linarith only [(div_le_iff₀ hk).mp hexp, add_one_le_exp (κ/2*T)]⟩
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp hevent
  refine ⟨d,hd₀,fun t => ?_⟩
  obtain ⟨T,hT,htrace⟩ := h δ hd hd' (max t t₀)
  obtain ⟨⟨h1,hR,ha,hb⟩,htail,hlinear,hlog,hexp⟩ :=
    h₀ T ((le_max_right _ _).trans hT)
  let a := T-2*radius T δ
  let b := T+2*radius T δ+1
  have hT₀ : 0 ≤ T := (by norm_num : (0:ℝ) ≤ 1).trans h1
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hwidth : b-a ≤ T := by dsimp [a,b]; linarith only [ha,hb,hT₀]
  have hdR : d*T ≤ 2*radius T δ := by
    dsimp [d,radius]
    nlinarith only [mul_nonneg (show 0 ≤ 9/10 - 2*δ by linarith) (mul_nonneg hd.le hT₀)]
  have hleft : a ≤ T-log 2 := by dsimp [a]; linarith
  have hright : (1+d)*T ≤ b := by dsimp [b]; linarith only [hdR]
  have hb₂ : b ≤ 2*T := by dsimp [b]; linarith only [hb,hT₀]
  obtain ⟨z,hscalar⟩ := scalarPrefix_integral_bound P hT₀ ha hab hb
  refine ⟨T,(le_max_left _ _).trans hT,z,?_⟩
  refine (dyadicHead_integral_le_scalarPrefix P hleft hright hb₂ z).trans (hscalar.trans ?_)
  have herror : 73728 * (b-a) * T^2 * exp (-(13/50*T)) ≤ 18432*T := by
    nlinarith only [mul_le_mul hwidth htail (by positivity : 0 ≤ 4*T^2*exp (-(13/50*T))) hT₀]
  have hhalf : exp (2*δ*T) ≤ exp (κ/2*T) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hT₀
  have hs : (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤
      exp (κ/2*T) := htrace.trans hhalf
  calc
    _ ≤ 33 * exp (κ/2*T) := by linarith only [hs,herror,hlinear]
    _ ≤ exp (κ/2*T) * exp (κ/2*T) := mul_le_mul_of_nonneg_right hexp (exp_nonneg _)
    _ = exp (κ*T) := by rw [← exp_add]; congr 1; ring

theorem cofinal_dyadicHead_of_optimalEnergy (P : PlaceChoices)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/1000 → ∀ t : ℝ, ∃ T ≥ t,
      optimalEnergy P T (T-2*radius T δ) (T+2*radius T δ+1) ≤ exp (2*δ*T)) :
    DyadicHeadBudget P := by
  apply cofinal_dyadicHead_of_tracePower
  intro δ hd hd' t
  obtain ⟨T,hT,hE⟩ := h δ hd hd' t
  exact ⟨T,hT,(tracePower_integral_le_optimalEnergy P T _ _).trans hE⟩

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.scalarPrefix_eq_dyadicHead
#print axioms CylinderBand.Twelve.dyadicHead_integral_le_scalarPrefix
#print axioms CylinderBand.Twelve.cofinal_dyadicHead_of_tracePower
#print axioms CylinderBand.Twelve.cofinal_dyadicHead_of_optimalEnergy

-- Lean prints the mangled internal name for this private proof.
 #print axioms CylinderBand.Twelve.scalarEnergy_integrableOn
