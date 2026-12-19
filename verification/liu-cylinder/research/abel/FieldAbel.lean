import AbelOscillation
import DedekindRationalLogDerivative
import DedekindZetaRegularization

/-!
# The field Abel remainder and arithmetic oscillation

I use the Euler coefficients at every prime power and the pole-removed continuation.
No location hypothesis on zeros enters the argument.
-/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture AbelOscillation Filter Asymptotics Complex
open scoped Topology ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

def smooth (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, numberFieldMangoldt K n * ((n : ℝ)⁻¹ - x⁻¹)

def remainder (c x : ℝ) : ℝ := smooth K x - Real.log x - c

def coeff (n : ℕ) : ℂ := numberFieldMangoldt K n

theorem rem_eq (c x : ℝ) : rem (coeff K) c x = (remainder K c x : ℂ) := by
  unfold rem remainder smooth pref down coeff
  push_cast
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, div_eq_mul_inv]

lemma coeff_bounds (n : ℕ) :
    0 ≤ numberFieldMangoldt K n ∧
    ‖coeff K n‖ ≤ (Module.finrank ℚ K : ℝ) * n := by
  unfold coeff
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [numberFieldMangoldt_primePower K hp hk]
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hl := Real.log_nonneg hp1
    have hpos : 0 ≤ (residueDegreeMass K p k : ℝ) * Real.log p := by positivity
    rw [norm_real, Real.norm_of_nonneg hpos]
    refine ⟨hpos, mul_le_mul (by exact_mod_cast residueDegreeMass_le_finrank K hp k)
      ?_ hl (Nat.cast_nonneg _)⟩
    have hpk : p ≤ p^k := Nat.le_self_pow hk.ne' p
    have : (p : ℝ) ≤ ↑(p^k) := by exact_mod_cast hpk
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hp1)]
  · rw [numberFieldMangoldt_off_primePowers K h]
    simp only [ofReal_zero, norm_zero, le_refl, true_and]
    positivity

/-- Monotonicity is used only for interpolation between adjacent integer cutoffs. -/
lemma smooth_mono : MonotoneOn (smooth K) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hxp : 0 < x := zero_lt_one.trans_le hx
  unfold smooth
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, numberFieldMangoldt K n * ((n : ℝ)⁻¹ - y⁻¹) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (sub_le_sub_left (inv_anti₀ hxp hxy) _) (coeff_bounds K n).1
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hxy))
      intro n hn _
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
      refine mul_nonneg (coeff_bounds K n).1 (sub_nonneg.mpr ?_)
      exact inv_anti₀ (by exact_mod_cast (show 0 < n from h₁))
        ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (hxp.trans_le hxy).le))

private theorem fieldSeries {Z F : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (he : ∀ w ≠ 1, F w = (w - 1) * Z w) (s : ℂ) (hs : 3 < s.re) :
    deriv F s = -((LSeries (coeff K) s - 1 / (s - 1)) * F s) := by
  have hs1 : 1 < s.re := by linarith
  have hn : s ≠ 1 := by rintro rfl; norm_num at hs
  have hdiff := hZ.1.differentiableAt (isOpen_compl_singleton.mem_nhds
    (show s ∈ ({1}ᶜ : Set ℂ) from hn))
  have heq : Z =ᶠ[𝓝 s] NumberField.dedekindZeta K := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs1)] with z hz
    exact hZ.2 z hz
  have hder : HasDerivAt F (1 * Z s + (s-1) * deriv Z s) s := by
    apply (((hasDerivAt_id' s).sub_const 1).mul hdiff.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hn] with z hz
    exact he z hz
  obtain ⟨hnz, hsumm⟩ := dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs1
  have he' : LSeries (coeff K) s = -logDeriv (NumberField.dedekindZeta K) s := hsumm.LSeries_eq
  rw [hder.deriv, he s hn, he', logDeriv_apply, heq.eq_of_nhds, heq.deriv_eq]
  have : s - 1 ≠ 0 := sub_ne_zero.mpr hn
  field_simp
  ring

/-- An eventual estimate alone excludes every zero strictly to its right. -/
theorem zero_free_of_bound {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {θ c : ℝ} (ht : θ < 1) (h : remainder K c =O[atTop] (· ^ (θ - 1) : ℝ → ℝ))
    (w : ℂ) (hw : θ < w.re) (h1 : w ≠ 1) : Z w ≠ 0 := by
  obtain ⟨F,hF,he⟩ := exists_entire_dedekind_regularization hZ
  have hn : F 4 ≠ 0 := by
    rw [he _ (by norm_num), hZ.2 _ (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K (s := 4) (by norm_num)).1
  have hR : rem (coeff K) c =O[atTop] (· ^ (θ - 1) : ℝ → ℝ) := by
    simp only [isBigO_iff, rem_eq, norm_real] at h ⊢
    exact h
  have hf := zero_free ht (Nat.cast_nonneg (Module.finrank ℚ K)) (fun n => (coeff_bounds K n).2)
    hF hn (fieldSeries K hZ he) hR w hw
  intro hz
  apply hf
  rw [he w h1, hz, mul_zero]

#print axioms zero_free_of_bound


/-- One lower reading before x and one upper reading after x suffice.
The uncentered sum is monotone. The logarithm on the whole interval costs at most
the interval length divided by the lower endpoint. -/
theorem bracket {θ B D c x m n : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hm : 1 ≤ m) (hl : m ≤ x) (hr : x ≤ n)
    (hsize : x ≤ 4 * m) (hgap : n - m ≤ D * x ^ θ)
    (hlo : -(B * m ^ (θ - 1)) ≤ remainder K c m)
    (hhi : remainder K c n ≤ B * n ^ (θ - 1)) :
    |remainder K c x| ≤ 4 * (B + D) * x ^ (θ - 1) := by
  have mp := zero_lt_one.trans_le hm
  have xp := mp.trans_le hl
  have np := xp.trans_le hr
  have hpow := Real.rpow_nonneg xp.le θ
  have scale : x ^ θ / m ≤ 4 * x ^ (θ - 1) := by
    rw [Real.rpow_sub_one xp.ne', ← mul_div_assoc, div_le_div_iff₀ mp xp]
    nlinarith [mul_le_mul_of_nonneg_left hsize hpow]
  have hpm : m ^ (θ - 1) ≤ 4 * x ^ (θ - 1) := by
    rw [Real.rpow_sub_one mp.ne']
    exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow mp.le hl hθ) mp.le).trans scale
  have hpn : n ^ (θ - 1) ≤ 4 * x ^ (θ - 1) := by
    have h := Real.rpow_le_rpow_of_nonpos xp hr (show θ - 1 ≤ 0 by linarith)
    linarith [Real.rpow_nonneg xp.le (θ - 1)]
  have loggap : Real.log n - Real.log m ≤ D * (4 * x ^ (θ - 1)) := by
    rw [← Real.log_div np.ne' mp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos np mp)).trans ?_
    rw [show n/m - 1 = (n-m)/m by field_simp]
    refine (div_le_div_of_nonneg_right hgap mp.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left scale hD
  have hsm := smooth_mono K hm (hm.trans hl) hl
  have hsn := smooth_mono K (hm.trans hl) (hm.trans (hl.trans hr)) hr
  have hlogm := Real.log_le_log mp hl
  have hlogn := Real.log_le_log xp hr
  unfold remainder at hlo hhi ⊢
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hpm hB]
  · linarith [mul_le_mul_of_nonneg_left hpn hB]

/-- The two test windows straddle the gap between N and N+1. -/
def Lower (θ D : ℝ) (N m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ N ∧ (N : ℝ) ≤ 2 * m ∧ (N : ℝ) - m ≤ D * (N : ℝ)^θ

def Upper (θ D : ℝ) (N n : ℕ) : Prop :=
  N + 1 ≤ n ∧ (n : ℝ) - (N + 1 : ℝ) ≤ D * (N : ℝ)^θ

/-- A sparse, one-sided criterion with no constraints on the unsampled readings. -/
theorem bound_of_brackets {θ B D c : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∀ᶠ N : ℕ in atTop,
      (∃ m, Lower θ D N m ∧ -(B * (m : ℝ) ^ (θ - 1)) ≤ remainder K c m) ∧
      (∃ n, Upper θ D N n ∧ remainder K c n ≤ B * (n : ℝ) ^ (θ - 1))) :
    remainder K c =O[atTop] (· ^ (θ - 1) : ℝ → ℝ) := by
  apply isBigO_iff.mpr
  refine ⟨4 * (B + (2*D+1)), ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨⟨m, ⟨hm, hml, hmz, hmg⟩, hlo⟩, ⟨n, ⟨hnr, hng⟩, hhi⟩⟩ := hx
  have hx0 := zero_le_one.trans hx1
  have hfloor := Nat.floor_le hx0
  have hceil := Nat.lt_floor_add_one x
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hml' : (m : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hml
  have hnr' : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hnr
  have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor hθ) hD
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact bracket K hθ ht hB (by positivity) hm1 (hml'.trans hfloor) (hceil.le.trans hnr')
    (by linarith) (by linarith [Real.one_le_rpow hx1 hθ]) hlo hhi

/-- If a zero lies to the right of θ, arbitrarily late whole windows have one
strict sign and exceed the prescribed scale at every integer in the window. -/
theorem zero_forces_runs {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1)
    {w : ℂ} (hw : θ < w.re) (h1 : w ≠ 1) (hz : Z w = 0)
    (c : ℝ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ᶠ N : ℕ in atTop,
      (∀ m, Lower θ D N m → remainder K c m < -(B * (m : ℝ) ^ (θ - 1))) ∨
      (∀ n, Upper θ D N n → B * (n : ℝ) ^ (θ - 1) < remainder K c n) := by
  intro h
  apply zero_free_of_bound K hZ ht (bound_of_brackets K hθ ht hB hD (c := c) ?_) w hw h1 hz
  filter_upwards [h] with N hN
  push Not at hN
  exact hN

#print axioms bracket
#print axioms bound_of_brackets
#print axioms zero_forces_runs


theorem zero_forces_oscillation {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1)
    {w : ℂ} (hw : θ < w.re) (h1 : w ≠ 1) (hz : Z w = 0)
    (c : ℝ) {B : ℝ} (hB : 0 ≤ B) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ B * (N : ℝ) ^ (θ - 1) < |remainder K c N| := by
  obtain ⟨N, hr, hN⟩ := ((zero_forces_runs K hZ hθ ht hw h1 hz c hB (D := 0) le_rfl).and_eventually
    (eventually_ge_atTop (max N₀ 1))).exists
  obtain ⟨h₀,hN⟩ := max_le_iff.mp hN
  rcases hr with hl | hh
  · have h := hl N ⟨hN,le_rfl,by linarith [Nat.cast_nonneg (α := ℝ) N], by simp⟩
    exact ⟨N,h₀,hN,lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
  · have h := hh (N+1) ⟨le_rfl, by simp⟩
    exact ⟨N+1,h₀.trans (Nat.le_succ _),Nat.succ_pos _,h.trans_le (le_abs_self _)⟩

/-- One center for all exponents, integer cutoffs only. No bound uniform in the
field, the exponent or the finite initial segment is required. -/
def Bound : Prop :=
  ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ B ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    |remainder K c N| ≤ B * (N : ℝ)^((1/2 + ε) - 1)

/-- A version allowing the center to depend on the exponent. -/
theorem rh_of_decay
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∃ B ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      |remainder K c N| ≤ B * (N : ℝ)^((1/2 + ε) - 1)) : DedekindZetaRH K := by
  obtain ⟨Z,hZ,hreflect⟩ := exists_dedekind_continuation_with_reflection K
  have hr (w : ℂ) (hlo : 1/2 < w.re) (hhi : w.re < 1) (hz : Z w = 0) : False := by
    let ε := (w.re - 1/2)/2
    obtain ⟨c,B,hB,hb⟩ := h ε (by unfold ε; linarith)
    obtain ⟨N₀,hh⟩ := eventually_atTop.1 hb
    have hw : 1/2 + ε < w.re := by unfold ε; linarith
    have h1 : w ≠ 1 := by rintro rfl; norm_num at hhi
    obtain ⟨N,hN,_,hbad⟩ := zero_forces_oscillation K hZ (by unfold ε; linarith)
      (hw.trans hhi) hw h1 hz c hB N₀
    exact (hh N hN).not_gt hbad
  apply (dedekindZetaRH_iff_strip hZ).2
  intro w hlo hhi hz
  refine le_antisymm (le_of_not_gt (fun h => hr w h hhi hz)) ?_
  by_contra! hw
  exact hr (1 - conj w) (by simp; linarith) (by simp; linarith) (hreflect w hlo hhi hz)

theorem rh_of_bound (h : Bound K) : DedekindZetaRH K := by
  obtain ⟨c,hc⟩ := h
  exact rh_of_decay K fun ε hε => ⟨c, hc ε hε⟩

#print axioms zero_forces_oscillation
#print axioms rh_of_decay
#print axioms rh_of_bound

end FieldTarget.Abel
