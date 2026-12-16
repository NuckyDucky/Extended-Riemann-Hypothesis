import LiuAverageCharacter
import Mathlib.Topology.MetricSpace.Thickening

/-! Extend the fixed-disk estimate to a strip of any fixed finite height.
The height is chosen first. Its admissible width can depend on the
height. We track that dependence in the rate. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Real Metric LiuPrime Finset Topology DirichletCharacter

theorem nonzero_strip {f : ℂ → ℂ} (hf : Continuous f)
    (hne : ∀ s : ℂ, s.re = 1 → f s ≠ 0) (H : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a : ℝ, a ≤ r →
      ∀ z ∈ rectangle r a H, f (1+z) ≠ 0 := by
  let S := (fun t : ℝ => 1 + point 0 t) '' Set.Icc (-H) H
  have hs : IsCompact S := isCompact_Icc.image (by unfold point; fun_prop)
  have hsub : S ⊆ {s : ℂ | f s ≠ 0} := by
    rintro _ ⟨t,_,rfl⟩
    exact hne _ (by simp [point])
  obtain ⟨d,hd,h⟩ := hs.exists_thickening_subset_open (isOpen_ne_fun hf continuous_const) hsub
  let r := min 1 (d/2)
  have hr : r ≤ d/2 := min_le_right _ _
  refine ⟨r,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  intro a ha z hz
  apply h
  refine Metric.mem_thickening_iff.mpr ⟨1+point 0 z.im,⟨z.im,hz.2,rfl⟩,?_⟩
  have hx : |z.re| ≤ r := abs_le.mpr ⟨hz.1.1,hz.1.2.trans ha⟩
  rw [dist_eq_norm,add_sub_add_left_eq_sub]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simpa [point] using (show |z.re| < d by linarith)

theorem zeta_strip (H : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a : ℝ, a ≤ r →
      ∀ z ∈ rectangle r a H, poleRemoved (1+z) ≠ 0 := by
  apply nonzero_strip entire_removed.continuous
  intro s hs
  by_cases h : s = 1
  · simp [h,poleRemoved]
  rw [poleRemoved,Function.update_of_ne h]
  exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs.ge)

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {s : ℕ → ℝ}

theorem twist_strip (hχ : ∀ n : ℕ, (s n:ℂ) = χ n) (hne : χ ≠ 1) (H : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ b a : ℝ, 0 < a → a ≤ r → extendsOn (twist b s) r a H := by
  obtain ⟨r,hr,hr',hz⟩ := zeta_strip H
  obtain ⟨q,hq,_,hl⟩ := nonzero_strip (differentiable_LFunction hne).continuous
    (fun _ h => LFunction_ne_zero_of_one_le_re χ (Or.inl hne) h.ge) H
  refine ⟨min r q, lt_min hr hq, (min_le_left _ _).trans hr',?_⟩
  intro b a ha har
  have h1 : min r q ≤ r := min_le_left _ _
  have h2 : min r q ≤ q := min_le_right _ _
  refine twist_extends b hχ hne ha (rational_extends ha ?_) ?_
  · intro z h
    exact hz a (har.trans h1) z ⟨⟨(neg_le_neg h1).trans h.1.1,h.1.2⟩,h.2⟩
  · intro z h
    exact hl a (har.trans h2) z ⟨⟨(neg_le_neg h2).trans h.1.1,h.1.2⟩,h.2⟩

/-- The vertical edge uses the smallest permitted u. The horizontal edge
must pay for the height and for a positive abscissa of convergence. -/
theorem strip_exponents {δ r H a γ T : ℝ}
    (hd : 0 < δ) (hδ : δ ≤ 1/16) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < T) (hT : 2*H^2 ≤ a*T)
    (hv : γ ≤ (1-δ)*r-beta δ/2*r^2) (hh : γ+2*a ≤ beta δ/2*H^2)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) :
    let u := T-(i:ℝ)/T
    let v := beta δ*T
    v*r ≤ u ∧ -u*r + v/2*r^2 ≤ -(γ*T) ∧
    u*a + v/2*a^2 - (v/2-1)*H^2 ≤ -(γ*T) := by
  obtain ⟨hb,hb',_⟩ := mesh_width hd hδ
  have hvr := mul_le_mul_of_nonneg_left hr' (mul_pos hb ht).le
  have hsmall := mul_le_mul_of_nonneg_right (hb'.trans hδ) ht.le
  have hm := mul_le_mul_of_nonneg_right hδ ht.le
  have hx : 0 ≤ (i:ℝ)/T := by positivity
  dsimp only
  refine ⟨by linarith,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hv ht.le,mul_le_mul_of_nonneg_right hi hr.le]
  · have h1 := mul_le_mul_of_nonneg_right (sub_le_self T hx) ha.le
    have h2 := mul_le_mul_of_nonneg_right (show beta δ*T ≤ T by linarith) (sq_nonneg a)
    have h3 := mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) ht.le
    linarith only [h1,h2,h3,hT,mul_le_mul_of_nonneg_right hh ht.le]

theorem strip_rate {δ r H γ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hr : 0 < r) (hr' : r ≤ 1) (hH : 0 < H)
    (hv : γ ≤ (1-δ)*r-beta δ/2*r^2) (hh : γ < beta δ/2*H^2)
    {c : ℕ → ℝ} (hpos : ∀ m, 0 ≤ c m)
    (hc : ∀ a : ℝ, 0 < a → Summable (lineMass c a))
    (he : ∀ a : ℝ, 0 < a → a ≤ r → extendsOn c r a H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset ℕ, (∑ m ∈ P, c m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
        1 + C*exp (-(γ*T)) := by
  have hb := (mesh_width hd hδ).1
  let a := min r ((beta δ/2*H^2-γ)/2)
  have ha : 0 < a := lt_min hr (by linarith)
  have har : a ≤ r := min_le_left _ _
  have hah : γ+2*a ≤ beta δ/2*H^2 := by
    linarith [show a ≤ (beta δ/2*H^2-γ)/2 from min_le_right _ _]
  obtain ⟨B,hB,hf⟩ := rectangle_bound hr ha hH (hc a ha) (he a ha har)
  refine ⟨B/(2*π),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4/beta δ),eventually_ge_atTop (2*H^2/a)] with T hT hA
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hv' : 4 ≤ beta δ*T := by rwa [mul_comm,← div_le_iff₀ hb]
  have haT : 2*H^2 ≤ a*T := by rwa [mul_comm a,← div_le_iff₀ ha]
  intro i hi P
  obtain ⟨hu,hl,hh'⟩ := strip_exponents hd hδ hr hr' ha (har.trans hr') ht haT hv hah hi
  have hx := hf _ _ (γ*T) hv' hu hl hh'
  have ht' := finite_upper (T-(i:ℝ)/T) (mul_pos hb ht) hpos ha (hc a ha) P
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*π by positivity)).mp
  refine ht'.trans ((add_le_add le_rfl hx).trans (le_of_eq ?_))
  field_simp

/-- The size of the difference of rates in the earlier fixed-disk estimate. -/
theorem disk_rate_ratio {δ r : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hr : 0 < r) (hr' : r ≤ 1) :
    640000000000000 * (beta δ*r^2/8) ≤ rate δ := by
  have h := mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith) (sq_nonneg δ)
  unfold rate beta
  linarith [show δ^2 ≤ 1/256 by nlinarith]

/-- This compares two error allowances, independent of the actual signed sum. -/
theorem slower_error {γ ρ : ℝ} (hγ : γ < ρ) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, C * exp (-(ρ*T)) < exp (-(γ*T)) := by
  filter_upwards [eventually_ge_atTop (C/(ρ-γ))] with T hT
  have h : C ≤ T*(ρ-γ) := (div_le_iff₀ (sub_pos.mpr hγ)).mp hT
  have h' : C < exp (T*(ρ-γ)) := by linarith [add_one_le_exp (T*(ρ-γ))]
  have ha : -(γ*T) = T*(ρ-γ) + -(ρ*T) := by ring
  rw [ha,exp_add]
  exact mul_lt_mul_of_pos_right h' (exp_pos _)

/-- For each fixed A choose height 2·10^6 √A before choosing δ.
A positive width at this height suffices for all small enough δ. -/
theorem any_multiple {c : ℕ → ℝ} (hpos : ∀ m, 0 ≤ c m)
    (hc : ∀ a : ℝ, 0 < a → Summable (lineMass c a))
    (he : ∀ H : ℝ, 0 < H → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ a : ℝ, 0 < a → a ≤ r → extendsOn c r a H)
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset ℕ, (∑ m ∈ P, c m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
        1 + C*exp (-(A*δ^2*T)) := by
  let H := 2000000*√A
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨r, hr, hr', h⟩ := he H hH
  have hn : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), A*δ^2 < (1-δ)*r-beta δ/2*r^2 := by
    have hx : Continuous (fun δ : ℝ => A*δ^2) := by fun_prop
    have hy : Continuous (fun δ : ℝ => (1-δ)*r-beta δ/2*r^2) := by unfold beta; fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt hx hy).mem_nhds (by simpa [beta] using hr))
  filter_upwards [hn, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with δ hv hd
  have hh : A*δ^2 < beta δ/2*H^2 := by
    unfold beta H
    rw [mul_pow,sq_sqrt hA.le]
    linarith only [mul_pos hA (sq_pos_of_pos hd.1)]
  exact strip_rate hd.1 hd.2.le hr hr' hH hv.le hh hpos hc h

theorem rational_multiple {A : ℝ} (hA : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset ℕ, (∑ m ∈ P, rational m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
        1 + C*exp (-(A*δ^2*T)) := by
  refine any_multiple rational_nonneg (fun _ ha => rational_summable ha) ?_ hA
  intro H _
  obtain ⟨r,hr,hr',h⟩ := zeta_strip H
  exact ⟨r,hr,hr',fun a ha har => rational_extends ha (h a har)⟩

theorem twist_multiple (hχ : ∀ n : ℕ, (s n:ℂ) = χ n) (hne : χ ≠ 1)
    (hs : ∀ n, |s n| ≤ 1) {b : ℝ} (hb : |b| ≤ 1) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset ℕ, (∑ m ∈ P, twist b s m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
        1 + C*exp (-(A*δ^2*T)) := by
  refine any_multiple (fun n => (twist_bounds hb hs n).1)
    (fun _ ha => twist_summable hb hs ha) ?_ hA
  intro H _
  obtain ⟨r,hr,hr',h⟩ := twist_strip hχ hne H
  exact ⟨r,hr,hr',h b⟩

theorem multiple_gap {A : ℝ} (hA : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < A*δ^2 ∧ A*δ^2 < rate δ ∧
      ∀ C : ℝ, ∀ᶠ T : ℝ in atTop, C * tolerance δ T < exp (-(A*δ^2*T)) := by
  have hx : Continuous (fun δ : ℝ => A*δ^2) := by fun_prop
  have hy : Continuous rate := by unfold rate; fun_prop
  have hn : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), A*δ^2 < rate δ :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt hx hy).mem_nhds (by norm_num [rate]))
  filter_upwards [hn,self_mem_nhdsWithin] with δ hd hδ
  refine ⟨mul_pos hA (sq_pos_of_pos hδ),hd,?_⟩
  intro C
  have ht (T : ℝ) : tolerance δ T = exp (-(rate δ*T)) := by
    unfold tolerance rate
    congr 1
    ring
  simp_rw [ht]
  exact slower_error hd C

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.zeta_strip
#print axioms FieldTarget.LiuAverage.twist_strip
#print axioms FieldTarget.LiuAverage.strip_rate
#print axioms FieldTarget.LiuAverage.disk_rate_ratio
#print axioms FieldTarget.LiuAverage.slower_error
#print axioms FieldTarget.LiuAverage.any_multiple
#print axioms FieldTarget.LiuAverage.rational_multiple
#print axioms FieldTarget.LiuAverage.twist_multiple
#print axioms FieldTarget.LiuAverage.multiple_gap
