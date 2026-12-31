import Join31

/-! How the circle differences behave under an unknown holomorphic filter. -/
noncomputable section
namespace SuperZeta.UnitGrid31
open Filter Metric MellinFilter31 QuartetShiftContinuation
open scoped Topology

def site (j : ℕ) : ℂ := (node 1 j)⁻¹

def jump (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  Real.circleAverage Y 0 ρ - Real.circleAverage Y 0 σ

def delayed (Y : ℂ → ℂ) (q : ℂ) : ℂ := q * Y q

def responseAt (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  jump (delayed Y) ρ σ / jump Y ρ σ

theorem radius_lt_one {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) : ρ < 1 :=
  (le_mul_of_one_le_right h.1.le (node_ge_one r)).trans_lt h.2.2

theorem analytic_restrict {A : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) : DiffContOnCl ℂ A (ball 0 |ρ|) := by
  rw [abs_of_pos h.1]
  exact DiffContOnCl.mk_ball (ha.differentiableOn.mono (ball_subset_ball (radius_lt_one h).le))
    (ha.continuousOn.mono (closedBall_subset_ball (radius_lt_one h)))

theorem on_sphere {A : ℂ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (ha : DiffContOnCl ℂ A (ball 0 |ρ|)) : ContinuousOn A (sphere 0 ρ) := by
  rw [abs_of_pos hp] at ha
  exact ha.continuousOn_ball.mono sphere_subset_closedBall

set_option maxHeartbeats 550000 in
theorem weighted_pole {A : ℂ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (ha : DiffContOnCl ℂ A (ball 0 |ρ|)) {j : ℕ} (hj : 1 < ρ * ‖node 1 j‖) :
    Real.circleAverage (fun q => A q * polePiece j q) 0 ρ =
      amplitude j * (A 0 - A (site j)) := by
  have hn : node 1 j ≠ 0 := Complex.exp_ne_zero _
  have hin : ‖site j‖ < ρ := by
    rw [site,norm_inv,← one_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mpr hj
  have inside : site j ∈ ball (0:ℂ) |ρ| := by
    rwa [mem_ball,dist_zero_right,abs_of_pos hp]
  have hd (q : ℂ) (hq : q ∈ sphere (0:ℂ) ρ) : q - site j ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hq
    exact sub_ne_zero.mpr (fun e => hin.ne (e ▸ hq))
  let C := fun q : ℂ => ((q-0)/(q-site j)) • A q
  have cs := on_sphere hp ha
  have cc : ContinuousOn C (sphere 0 ρ) :=
    ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) hd).smul cs
  have hm : Real.circleAverage C 0 ρ = A (site j) := ha.circleAverage_smul_div inside
  calc
    _ = Real.circleAverage (fun q => amplitude j • (A q - C q)) 0 ρ := by
      apply Real.circleAverage_congr_sphere
      intro q hq
      rw [abs_of_pos hp] at hq
      have hdq := hd q hq
      have hden : 1 - q * node 1 j ≠ 0 := by
        intro e
        apply hdq
        rw [sub_eq_zero,site,← one_div]
        exact (eq_div_iff hn).mpr (sub_eq_zero.mp e).symm
      simp only [C, polePiece,smul_eq_mul,sub_zero]
      have hmul : node 1 j * site j = 1 := mul_inv_cancel₀ hn
      have hratio : q / (q - site j) = -(q * node 1 j) / (1 - q * node 1 j) := by
        apply (div_eq_div_iff hdq hden).mpr
        linear_combination -q * hmul
      rw [hratio]
      field_simp
      ring
    _ = _ := by
      rw [Real.circleAverage_fun_smul,
        Real.circleAverage_fun_sub (cs.circleIntegrable hp.le) (cc.circleIntegrable hp.le),
        ha.circleAverage,hm,smul_eq_mul]

theorem weighted_mean {A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage (fun q => A q * H q + B q) 0 ρ =
      A 0 * data 0 + B 0 - ∑ j ∈ Finset.range r, amplitude j * A (site j) := by
  have da := analytic_restrict ha h
  have db := analytic_restrict hb h
  let U := fun j q => A q * polePiece j q
  have hi (j : ℕ) (hj : j ∈ Finset.range r) : CircleIntegrable (U j) 0 ρ := by
    apply ContinuousOn.circleIntegrable h.1.le
    unfold U polePiece
    simp only [div_eq_mul_inv]
    exact (on_sphere h.1 da).mul (continuousOn_const.mul
      (E31.CircleMean.outside_continuous h.1 (h.2.1 j (Finset.mem_range.mp hj))))
  have hs := rest_summable r h.1.le h.2.2
  let T := fun q : ℂ => ∑' k, rest r k * q^k
  have dt : DiffContOnCl ℂ T (ball 0 |ρ|) := E31.CircleMean.series_diff h.1 hs
  let V := fun q => A q * T q + B q
  have dv : DiffContOnCl ℂ V (ball 0 |ρ|) := (da.smul dt).add db
  have hm : (∑ j ∈ Finset.range r, Real.circleAverage (U j) 0 ρ) =
      (∑ j ∈ Finset.range r, amplitude j) * A 0 -
        ∑ j ∈ Finset.range r, amplitude j * A (site j) := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← mul_sub]
    exact weighted_pole h.1 da (h.2.1 j (Finset.mem_range.mp hj))
  have ht : T 0 = rest r 0 := by
    rw [show T 0 = ∑' k, rest r k * (0:ℂ)^k from rfl,tsum_eq_single 0]
    · simp
    intro k hk
    simp [zero_pow hk]
  calc
    _ = Real.circleAverage ((∑ j ∈ Finset.range r, U j) + V) 0 ρ := by
      apply Real.circleAverage_congr_sphere
      intro q hq
      rw [mem_sphere,dist_zero_right,abs_of_pos h.1] at hq
      have he : H q = G r q := H_eq_G (by rw [hq]; exact h.2.2)
      simp only [he,G,Pi.add_apply,Finset.sum_apply,U,polePiece,V,T,mul_add,
        Finset.mul_sum,add_assoc]
    _ = _ := by
      rw [Real.circleAverage_add (CircleIntegrable.sum _ hi)
        ((on_sphere h.1 dv).circleIntegrable h.1.le), Real.circleAverage_sum hi,
        hm,dv.circleAverage]
      have hc := cumulative h
      rw [mean_G h] at hc
      change _ + (A 0 * T 0 + B 0) = _
      rw [ht,← hc]
      ring

/-- An observation is specified by its local series only, independently of
the representative chosen at exceptional points of its continuation. -/
def through (Y A B : ℂ → ℂ) : Prop :=
  MeromorphicOn Y (ball 0 1) ∧
    ∀ᶠ q : ℂ in 𝓝 0, Y q = A q * (∑' k, data k * q^k) + B q

theorem through_exists {A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) :
    through (fun q => A q * H q + B q) A B := by
  refine ⟨(ha.meromorphicOn.mul H_meromorphic).add hb.meromorphicOn,?_⟩
  filter_upwards [germ_from_hasSum unified_recovery.1] with q hq
  rw [hq]

theorem filtered_mean {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage Y 0 ρ =
      A 0 * data 0 + B 0 - ∑ j ∈ Finset.range r, amplitude j * A (site j) := by
  have hw := through_exists ha hb
  rw [← weighted_mean ha hb h]
  apply mean_unique_on hy.1 hw.1 (convex_ball _ _).isPreconnected
    (mem_ball_self zero_lt_one) _ h.1.ne'
  · intro x hx
    rw [mem_sphere,abs_of_pos h.1] at hx
    exact mem_ball.mpr (hx.trans_lt (radius_lt_one h))
  · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hy.2,hw.2] with q hq eq
    exact hq.trans eq.symm

theorem filtered_jump {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    jump Y ρ σ = amplitude r * A (site r) := by
  rw [jump,filtered_mean ha hb hy h,filtered_mean ha hb hy g,Finset.sum_range_succ]
  ring

theorem delayed_jump {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    jump (delayed Y) ρ σ = site r * jump Y ρ σ := by
  have idA : AnalyticOnNhd ℂ (fun z : ℂ => z) (ball 0 1) := analyticOnNhd_id
  have hd : through (delayed Y) (delayed A) (delayed B) := by
    refine ⟨idA.meromorphicOn.mul hy.1,?_⟩
    filter_upwards [hy.2] with q hq
    simp only [delayed,hq,mul_add,mul_assoc]
  rw [filtered_jump (idA.mul ha) (idA.mul hb) hd h g,filtered_jump ha hb hy h g]
  change amplitude r * (site r * A (site r)) = _
  ring

theorem erased_iff {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    jump Y ρ σ = 0 ↔ A (site r) = 0 := by
  have hn : amplitude r ≠ 0 := mode_nonzero r 0
  rw [filtered_jump ha hb hy h g,mul_eq_zero,or_iff_right hn]

theorem recover_site {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ)
    (hne : jump Y ρ σ ≠ 0) : responseAt Y ρ σ = site r := by
  exact (div_eq_iff hne).mpr (delayed_jump ha hb hy h g)

theorem uncalibrated_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧ (∀ j, 0 < R j ∧ R j < 1) ∧
    ∀ Y A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball 0 1) → AnalyticOnNhd ℂ B (ball 0 1) →
      through Y A B → ∀ j, jump Y (R j) (R (j+1)) ≠ 0 →
        decode j (responseAt Y (R j) (R (j+1)))⁻¹ = upper j := by
  obtain ⟨R,hm,ht,h⟩ := radius_sequence
  refine ⟨R,hm,ht,fun j => ⟨(h j).1,(h j).2.1⟩,?_⟩
  intro Y A B ha hb hy j hn
  rw [recover_site ha hb hy (h j).2.2 (h (j+1)).2.2 hn,site,inv_inv,decoded]

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.radius_lt_one
#print axioms SuperZeta.UnitGrid31.analytic_restrict
#print axioms SuperZeta.UnitGrid31.on_sphere
#print axioms SuperZeta.UnitGrid31.weighted_pole
#print axioms SuperZeta.UnitGrid31.weighted_mean
#print axioms SuperZeta.UnitGrid31.through_exists
#print axioms SuperZeta.UnitGrid31.filtered_mean
#print axioms SuperZeta.UnitGrid31.filtered_jump
#print axioms SuperZeta.UnitGrid31.delayed_jump
#print axioms SuperZeta.UnitGrid31.erased_iff
#print axioms SuperZeta.UnitGrid31.recover_site
#print axioms SuperZeta.UnitGrid31.uncalibrated_sequence
