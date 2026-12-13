import TraceReceiver

namespace CylinderBand.Twelve

open ArtinPrimitiveRootsConjecture FieldTarget FieldTarget.PrimePairs FieldTarget.MinimalCompositum
open PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open scoped Classical

open private boundedChannel from OptimalChannels
open private shell_sq traceSquares_le shell_sub from TraceProjection
open private scalarEnergy_integrableOn from TraceWindow

noncomputable section

theorem shell_zero_formula (y : Fin 4 → ℝ) : shell y 0 = 2*(y 0 + y 1 + y 2 - y 3) := by
  norm_num [shell, Q, Fin.sum_univ_succ]
  ring

/-- The one trace reading for the residue class 1 mod 12, with its original scale. -/
def projectedTracePower (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (x : ℝ) : ℝ :=
  exp x * (shell (fun j => channel (sieveState P T a z true x) (j,2)) 0)^2

theorem projectedTracePower_le (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (x : ℝ) :
    projectedTracePower P T a z x ≤ 16*tracePower P T a z x := by
  have h := mul_le_mul_of_nonneg_left
    (shell_sq (fun j => channel (sieveState P T a z true x) (j,2))) (exp_nonneg x)
  unfold projectedTracePower tracePower
  linarith only [h]

theorem projectedTracePower_integrableOn (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) :
    IntegrableOn (projectedTracePower P T a z) (Icc a b) := by
  have hm : Measurable (fun x => shell (fun j => channel (sieveState P T a z true x) (j,2)) 0) := by
    unfold shell
    exact (Finset.measurable_fun_sum _ (fun j _ =>
      (boundedChannel P T a b z true (j,2)).1.const_mul (Q 0 j))).const_mul 2
  have hfm : Measurable (projectedTracePower P T a z) :=
    continuous_exp.measurable.mul (hm.pow_const (2 : ℕ))
  exact ((tracePower_integrableOn P T a b z).const_mul 16).mono_nonneg hfm.aestronglyMeasurable
    (ae_of_all _ fun x => by unfold projectedTracePower; positivity)
    (ae_of_all _ fun x => projectedTracePower_le P T a z x)

/-- Removing the higher-power pulses from the single projected reading costs
twice its integrated square plus the explicit higher-power budget. -/
theorem scalarPrefix_integral_bound_of_projected (P : PlaceChoices) {T a b : ℝ} (hT : 0 ≤ T)
    (ha : 9/10*T ≤ a) (hab : a ≤ b) (hb : b ≤ 11/10*T) :
    ∃ z₀ : ℝ, (∫ x in Icc a b, exp x * (scalarPrefix P (cutoff T) x - z₀)^2) ≤
      2 * (∫ x in Icc a b, projectedTracePower P T a (optimalOffset P T a b) x) +
        73728 * (b-a) * T^2 * exp (-(13/50*T)) := by
  let z := optimalOffset P T a b
  let z₀ := shell (fun j => channel z (j,2)) 0
  let C := 73728 * T^2 * exp (-(13/50*T))
  let F (x : ℝ) := exp x * (scalarPrefix P (cutoff T) x - z₀)^2
  let G (x : ℝ) := 2 * projectedTracePower P T a z x + C
  have h (x : ℝ) (hx : x ∈ Icc a b) : F x ≤ G x := by
    let u := sieveState P T a z true x
    let v := errorVec P T a x true
    let y := shell (fun j => channel u (j,2)) 0
    let e := shell (fun j => channel v (j,2)) 0
    have hstate : Order.state P (cutoff T) z true x = fun i => u i - v i := by
      funext i
      simp [u, v, sieveState]
    have hread : scalarPrefix P (cutoff T) x - z₀ = y - e := by
      rw [← shell_state_eq, hstate]
      simp only [channel_sub, shell_sub, y, e]
    have he₁ := (shell_sq (fun j => channel v (j,2))).trans
      (mul_le_mul_of_nonneg_left (traceSquares_le v) (by norm_num))
    rw [parseval] at he₁
    have he₂ := mul_le_mul_of_nonneg_left he₁ (exp_pos x).le
    have hv := vector_sq P hT ha (hx.2.trans hb) true
    have hd : (y-e)^2 ≤ 2 * (y^2 + e^2) := by nlinarith only [sq_nonneg (y+e)]
    have hd' := mul_le_mul_of_nonneg_left hd (exp_pos x).le
    unfold F G C projectedTracePower
    rw [hread]
    change exp x * (y-e)^2 ≤ 2 * (exp x * y^2) + 73728 * T^2 * exp (-(13/50*T))
    change exp x * e^2 ≤ _ at he₂
    change exp x * norm2 v ≤ _ at hv
    linarith only [hd', he₂, hv]
  have ht := (projectedTracePower_integrableOn P T a b z).const_mul 2
  have hc : IntegrableOn (fun _ => C) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  have hg : IntegrableOn G (Icc a b) := ht.add hc
  have hf : IntegrableOn F (Icc a b) := scalarEnergy_integrableOn P (cutoff T) a b z₀
  refine ⟨z₀, (setIntegral_mono_on hf hg measurableSet_Icc h).trans_eq ?_⟩
  change (∫ x in Icc a b, 2 * projectedTracePower P T a z x + C) = _
  rw [integral_add ht hc, integral_const_mul, setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul]
  unfold C z
  ring

theorem cofinal_dyadicHead_of_projectedTracePower (P : PlaceChoices)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/1000 → ∀ t : ℝ, ∃ T ≥ t,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+1
      (∫ x in Icc a b, projectedTracePower P T a (optimalOffset P T a b) x) ≤ exp (2*δ*T)) :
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
      18432*T ≤ exp (κ/2*T) ∧ log 2 ≤ d*T ∧ 3 ≤ exp (κ/2*T) := by
    filter_upwards [geometry (l:=1) hd hd', eventual_unit,
      TertiaryWindow.linear_absorption 18432 κ (by norm_num) hk,
      eventually_ge_atTop (log 2 / d), eventually_ge_atTop (4/κ)]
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
  obtain ⟨z,hscalar⟩ := scalarPrefix_integral_bound_of_projected P hT₀ ha hab hb
  refine ⟨T,(le_max_left _ _).trans hT,z,?_⟩
  refine (dyadicHead_integral_le_scalarPrefix P hleft hright hb₂ z).trans (hscalar.trans ?_)
  have herror : 73728 * (b-a) * T^2 * exp (-(13/50*T)) ≤ 18432*T := by
    nlinarith only [mul_le_mul hwidth htail (by positivity : 0 ≤ 4*T^2*exp (-(13/50*T))) hT₀]
  have hhalf : exp (2*δ*T) ≤ exp (κ/2*T) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hT₀
  have hs : (∫ x in Icc a b, projectedTracePower P T a (optimalOffset P T a b) x) ≤
      exp (κ/2*T) := htrace.trans hhalf
  calc
    _ ≤ 3 * exp (κ/2*T) := by linarith only [hs,herror,hlinear]
    _ ≤ exp (κ/2*T) * exp (κ/2*T) := mul_le_mul_of_nonneg_right hexp (exp_nonneg _)
    _ = exp (κ*T) := by rw [← exp_add]; congr 1; ring

/-- The cofinal bound for the single projected square. -/
def ProjectedTraceBudget (P : PlaceChoices) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/1000 → ∀ t : ℝ, ∃ T ≥ t,
    let a := T-2*radius T δ
    let b := T+2*radius T δ+1
    (∫ x in Icc a b, projectedTracePower P T a (optimalOffset P T a b) x) ≤ exp (2*δ*T)

theorem tower_of_projectedTracePower (P : PlaceChoices) (h : ProjectedTraceBudget P) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField :=
  ChannelDyadic.tower_of_restricted_cylinder P (cofinal_dyadicHead_of_projectedTracePower P h)

/-- Failure of the fixed-tower conclusion forces recurring excess in the same
residue-one trace reading, with one fixed radius parameter. -/
theorem persistent_projected_trace_excess (P : PlaceChoices)
    (hbad : ¬ (DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/1000 ∧ ∃ t : ℝ, ∀ T ≥ t,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+1
      exp (2*δ*T) < ∫ x in Icc a b, projectedTracePower P T a (optimalOffset P T a b) x := by
  by_contra hn
  apply hbad
  apply tower_of_projectedTracePower
  intro δ hd hd' t
  by_contra h
  refine hn ⟨δ, hd, hd', t, fun T hT => lt_of_not_ge ?_⟩
  exact fun hE => h ⟨T, hT, hE⟩

end

end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.shell_zero_formula
#print axioms CylinderBand.Twelve.projectedTracePower_le
#print axioms CylinderBand.Twelve.projectedTracePower_integrableOn
#print axioms CylinderBand.Twelve.scalarPrefix_integral_bound_of_projected
#print axioms CylinderBand.Twelve.cofinal_dyadicHead_of_projectedTracePower
#print axioms CylinderBand.Twelve.tower_of_projectedTracePower
#print axioms CylinderBand.Twelve.persistent_projected_trace_excess
