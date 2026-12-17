import LiuNewtonMirror

/-! A one-sided coefficient bound for the logarithmic derivative, taken
only at a real centre. The comparison factor is a rational function. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Filter Topology Metric
open scoped ComplexOrder

def Expansion (F : ℂ → ℂ) (a : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => (q n:ℂ) * z^n) (-logDeriv F (a-z))

def Lower (q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, 0 ≤ q n + (M:ℝ) / R^(n+1)

theorem from_series {L : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => c n * z^n) (L z)) :
    AnalyticAt ℂ L 0 ∧ ∀ n, coeff L n = c n := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt L p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with z hz
    simpa only [zero_add,p,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,
      mul_comm] using hz
  refine ⟨hp.analyticAt,fun n => ?_⟩
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have h' := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he) n
  simpa only [coeff,div_eq_inv_mul] using h'

theorem geom {R : ℝ} (hR : 0 < R) (b : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => ((b/R^(n+1):ℝ):ℂ) * z^n) (b/((R:ℂ)-z)) := by
  have h0 : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  filter_upwards [ball_mem_nhds (0:ℂ) hR] with z hz
  rw [mem_ball,dist_zero_right] at hz
  have h1 : ‖z/(R:ℂ)‖ < 1 := by
    rw [norm_div,Complex.norm_of_nonneg hR.le,div_lt_one hR]
    exact hz
  have hs := (hasSum_geometric_of_norm_lt_one h1).mul_left ((b:ℂ)/R)
  have hx : (R:ℂ)-z ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,Complex.norm_of_nonneg hR.le] at hz
    exact (lt_irrefl _ hz)
  rw [show (b:ℂ)/R * (1-z/(R:ℂ))⁻¹ = b/((R:ℂ)-z) by
    rw [← div_eq_mul_inv]; field_simp] at hs
  refine hs.congr_fun fun n => ?_
  push_cast
  rw [div_pow,pow_succ]
  ring

def corrected (F : ℂ → ℂ) (a R : ℝ) (M : ℕ) (z : ℂ) :=
  ((R:ℂ)^M / F a) * (F (a-z) / ((R:ℂ)-z)^M)

def adjusted (F : ℂ → ℂ) (a R : ℝ) (M : ℕ) (z : ℂ) :=
  -logDeriv F (a-z) + (M:ℂ)/((R:ℂ)-z)

theorem adjusted_series {F : ℂ → ℂ} {a R : ℝ} {q : ℕ → ℝ} (hR : 0 < R)
    (hex : Expansion F a q) (M : ℕ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => ((q n + (M:ℝ)/R^(n+1):ℝ):ℂ)*z^n)
      (adjusted F a R M z) := by
  filter_upwards [hex,geom hR M] with z h₁ h₂
  simpa only [Complex.ofReal_add,add_mul,adjusted,Complex.ofReal_natCast] using h₁.add h₂

theorem corrected_diff {F : ℂ → ℂ} {a R : ℝ} (hF : Differentiable ℂ F)
    (ha : F a ≠ 0) (hR : 0 < R) (M : ℕ) :
    DifferentiableOn ℂ (corrected F a R M) (ball 0 R) ∧
    corrected F a R M 0 = 1 ∧
    deriv (corrected F a R M) =ᶠ[𝓝 0] corrected F a R M * adjusted F a R M := by
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hd (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : (R:ℂ)-z ≠ 0 := by
    intro he
    rw [mem_ball,dist_zero_right,← sub_eq_zero.mp he,Complex.norm_of_nonneg hR.le] at hz
    exact lt_irrefl _ hz
  refine ⟨?_,?_,?_⟩
  · intro z hz
    unfold corrected
    have A : DifferentiableAt ℂ (fun x : ℂ => F (a-x)) z :=
      (hF _).comp z ((hasDerivAt_id' z).const_sub (a:ℂ)).differentiableAt
    have B : DifferentiableAt ℂ (fun x : ℂ => ((R:ℂ)-x)^M) z :=
      ((hasDerivAt_id' z).const_sub (R:ℂ)).differentiableAt.pow M
    exact ((A.div B (pow_ne_zero M (hd z hz))).const_mul _).differentiableWithinAt
  · simp only [corrected,sub_zero]
    field_simp
  have hn : ∀ᶠ z : ℂ in 𝓝 0, F (a-z) ≠ 0 :=
    (hF.continuous.comp (continuous_const.sub continuous_id)).continuousAt.eventually_ne
      (by simpa using ha)
  filter_upwards [ball_mem_nhds (0:ℂ) hR,hn] with z hz hne
  let A := fun u : ℂ => (a:ℂ)-u
  let B := fun u : ℂ => (R:ℂ)-u
  have da : HasDerivAt A (-1) z := by simpa using (hasDerivAt_id' z).const_sub (a:ℂ)
  have db : HasDerivAt B (-1) z := by simpa using (hasDerivAt_id' z).const_sub (R:ℂ)
  have hc : (R:ℂ)^M / F a ≠ 0 := div_ne_zero (pow_ne_zero _ hr) ha
  have he : corrected F a R M z ≠ 0 := mul_ne_zero hc (div_ne_zero hne (pow_ne_zero _ (hd z hz)))
  have hl : logDeriv (corrected F a R M) z = adjusted F a R M z := by
    unfold corrected adjusted
    rw [logDeriv_const_mul z _ hc,logDeriv_fun_div (f:=fun t => F (A t))
      (g:=fun t => B t ^ M) z hne (pow_ne_zero _ (hd z hz))
      ((hF _).comp z da.differentiableAt) (db.differentiableAt.pow _),
      logDeriv_fun_comp (hF _) da.differentiableAt,logDeriv_fun_pow db.differentiableAt,
      logDeriv_apply B,da.deriv,db.deriv]
    unfold A B
    ring
  rw [logDeriv_apply,div_eq_iff he,mul_comm] at hl
  exact hl

theorem disk_of_lower {F : ℂ → ℂ} {a R : ℝ} {q : ℕ → ℝ}
    (hF : Differentiable ℂ F) (ha : F a ≠ 0) (hR : 0 < R)
    (hex : Expansion F a q) (hb : Lower q R)
    {s : ℂ} (hs : dist s (a:ℂ) < R) : F s ≠ 0 := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨hg,h₀,he⟩ := corrected_diff hF ha hR M
  obtain ⟨hl,hc⟩ := from_series (adjusted_series hR hex M)
  have hp : ∀ n, 0 ≤ coeff (adjusted F a R M) n := by
    intro n
    rw [hc n]
    exact_mod_cast hM n
  have hz : (a:ℂ)-s ∈ ball (0:ℂ) R := by
    rwa [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm]
  have hn := nonzero hR hg hl h₀ he hp hz
  intro hx
  simp only [corrected,sub_sub_cancel,hx,zero_div,mul_zero,ne_eq,not_true_eq_false] at hn

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.disk_of_lower
