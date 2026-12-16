import LiuNewtonRadius
import LiuNewtonBatch
import Mathlib.Analysis.Analytic.Order

/-! Remove the nearest zeros of a nonzero entire function.
Their logarithmic contributions determine the leading coefficient shell. -/
noncomputable section
namespace FieldTarget.NewtonReview
open Metric Filter Topology Complex Set Newton

variable {F : ℂ → ℂ} {a d R : ℝ}

theorem remove_zero {x : ℂ} (hF : Differentiable ℂ F) (h0 : F a ≠ 0) (hx : F x = 0) :
    ∃ (k : ℕ) (G : ℂ → ℂ), 0 < k ∧ Differentiable ℂ G ∧ G x ≠ 0 ∧
      F = fun z => (z-x)^k * G z := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have ht := ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ (a:ℂ)) (mem_univ x)
    (by rw [(ha _ (mem_univ _)).analyticOrderAt_eq_zero.mpr h0]; simp)
  obtain ⟨g,hg,hg₀,he⟩ := (hF.analyticAt x).analyticOrderAt_ne_top.mp ht
  let k := analyticOrderNatAt F x
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh : F x = (x-x)^k • g x := he.eq_of_nhds
    apply hg₀
    simpa [hx,h] using hh.symm
  let G := fun z => if z = x then g x else F z / (z-x)^k
  have hn (z : ℂ) (hz : z ≠ x) : (z-x)^k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨k,G,hk,?_,by simpa [G] using hg₀,?_⟩
  · intro z
    by_cases hz : z = x
    · subst z
      apply hg.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      by_cases h : w = x
      · simp [G,h]
      change F w = (w-x)^k • g w at hw
      simp only [G,ite_eq_right h,hw,smul_eq_mul,mul_div_cancel_left₀ _ (hn w h)]
    · apply ((hF z).div (by fun_prop : DifferentiableAt ℂ (fun w => (w-x)^k) z)
        (hn z hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp [G,hw]
  · funext z
    by_cases h : z = x
    · simp [h,hx,zero_pow hk.ne']
    simp [G,h,mul_div_cancel₀ _ (hn z h)]

theorem shifted_geom {x : ℂ} (hx : x ≠ 0) (k : ℕ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum
      (fun n : ℕ => ((k:ℂ)/x^(n+1)) * z^n) ((k:ℂ)/(x-z)) := by
  filter_upwards [ball_mem_nhds (0:ℂ) (norm_pos_iff.mpr hx)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  have h1 : ‖z/x‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hx)]
    exact hz
  have hs := (hasSum_geometric_of_norm_lt_one h1).mul_left ((k:ℂ)/x)
  have h : x-z ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e] at hz
    exact (lt_irrefl _ hz)
  rw [show (k:ℂ)/x * (1-z/x)⁻¹ = k/(x-z) by
    rw [← div_eq_mul_inv]; field_simp] at hs
  refine hs.congr_fun fun n => ?_
  rw [div_pow,pow_succ]
  ring

def LocalSeries (F : ℂ → ℂ) (a : ℝ) (q : ℕ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => q n * z^n) (-logDeriv F (a-z))

theorem remove_series {x : ℂ} {k : ℕ} {G : ℂ → ℂ} {q : ℕ → ℂ}
    (he : F = fun z => (z-x)^k * G z)
    (hG : Differentiable ℂ G) (hx : (a:ℂ)-x ≠ 0) (hG₀ : G a ≠ 0)
    (hs : LocalSeries F a q) :
    LocalSeries G a (fun n => q n + (k:ℂ)/((a:ℂ)-x)^(n+1)) := by
  have hg : ContinuousAt (fun z : ℂ => G (a-z)) 0 := hG.continuous.continuousAt.comp (by fun_prop : ContinuousAt (fun z : ℂ => (a:ℂ)-z) 0)
  have ht : ContinuousAt (fun z : ℂ => (a:ℂ)-z-x) 0 := by fun_prop
  filter_upwards [hs,shifted_geom hx k,hg.eventually_ne (by simpa using hG₀ : G (a-0) ≠ 0),
    ht.eventually_ne (by simpa using hx : (a:ℂ)-0-x ≠ 0)] with z hz hz' hg' ht'
  have h := hz.add hz'
  change G (a-z) ≠ 0 at hg'
  change (a:ℂ)-z-x ≠ 0 at ht'
  have hl : logDeriv (fun w : ℂ => (w-x)^k) (a-z) = (k:ℂ)/((a:ℂ)-x-z) := by
    have hd := (hasDerivAt_id' ((a:ℂ)-z)).sub_const x
    rw [show (fun w : ℂ => (w-x)^k) = (fun w => (w-x)^(k:ℤ)) by simp,
      logDeriv_fun_zpow hd.differentiableAt,logDeriv_apply,hd.deriv]
    simp only [Int.cast_natCast]
    rw [show (a:ℂ)-x-z = a-z-x by ring]
    ring
  rw [he,logDeriv_fun_mul (f:=fun w : ℂ => (w-x)^k) (g:=G) ((a:ℂ)-z) (pow_ne_zero k ht') hg'
      (by fun_prop) (hG _),hl,show ∀ b c : ℂ, -(b+c)+b = -c from fun b c => by ring] at h
  exact h.congr_fun (fun n => by ring)

theorem blank_shell {q : ℕ → ℂ} (hF : Differentiable ℂ F)
    (hd : 0 < d) (hne : ∀ z ∈ closedBall (a:ℂ) d, F z ≠ 0)
    (hs : LocalSeries F a q) :
    Tendsto (fun n => (d:ℂ)^(n+1) * q n) atTop (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := expand_closed hF.continuous hd hne
  let H : ℂ → ℂ := fun z => -logDeriv F (a-z)
  have hdif : DifferentiableOn ℂ H (ball 0 r) := by
    intro z hz
    have ha : (a:ℂ)-z ∈ ball (a:ℂ) r := by
      simpa only [mem_ball,dist_eq_norm,sub_zero,show (a:ℂ)-z-a = -z by ring,norm_neg] using hz
    have hh : DifferentiableAt ℂ (logDeriv F) (a-z) :=
      (hF.deriv _).div (hF _) (h _ ha)
    exact (hh.comp z ((hasDerivAt_id' z).const_sub (a:ℂ)).differentiableAt).neg.differentiableWithinAt
  have hz : (d:ℂ) ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right,Complex.norm_of_nonneg hd.le]
  have hq := (from_series (L:=H) (c:=q) hs).2
  have ht := (sum_on_ball hdif hz).summable.tendsto_atTop_zero.const_mul (d:ℂ)
  rw [mul_zero] at ht
  exact ht.congr' (.of_forall fun n => by rw [hq]; ring)

/-- Cauchy expansion with all shell points, allowing multiplicities. -/
theorem shell (s : Finset ℂ) {q : ℕ → ℂ} (hF : Differentiable ℂ F)
    (h0 : F a ≠ 0) (hd : 0 < d)
    (hzero : ∀ z, z ∈ s ↔ z ∈ closedBall (a:ℂ) d ∧ F z = 0)
    (hs : LocalSeries F a q) :
    ∃ w : ℂ → ℕ, (∀ x ∈ s, 0 < w x) ∧ Tendsto (fun n : ℕ =>
      (d:ℂ)^(n+1) * q n + ∑ x ∈ s, (w x:ℂ) * ((d:ℂ)/(a-x))^(n+1)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing F q with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    simp only [Finset.sum_empty, add_zero]
    exact blank_shell hF hd (fun z hz he => Finset.notMem_empty z ((hzero z).mpr ⟨hz,he⟩)) hs
  | @insert x s hx ih =>
    have hx0 := ((hzero x).mp (Finset.mem_insert_self _ _)).2
    obtain ⟨k,G,hk,hG,hgx,he⟩ := remove_zero hF h0 hx0
    have ha : (a:ℂ)-x ≠ 0 := sub_ne_zero.mpr (fun h => h0 (h ▸ hx0))
    have hg0 : G a ≠ 0 := by
      intro h
      apply h0
      simp [he,h]
    have hgzero (z : ℂ) : z ∈ s ↔ z ∈ closedBall (a:ℂ) d ∧ G z = 0 := by
      by_cases h : z = x
      · simp [h,hx,hgx]
      have hh := hzero z
      rw [Finset.mem_insert,or_iff_right h,he,mul_eq_zero,
        or_iff_right (pow_ne_zero _ (sub_ne_zero.mpr h))] at hh
      exact hh
    obtain ⟨w,hw,ht⟩ := ih hG hg0 hgzero (remove_series he hG ha hg0 hs)
    refine ⟨Function.update w x k,?_,?_⟩
    · intro y hy
      by_cases h : y = x
      · simpa [h] using hk
      simpa [h] using hw y ((Finset.mem_insert.mp hy).resolve_left h)
    apply ht.congr' (.of_forall fun n => ?_)
    rw [Finset.sum_insert hx,Function.update_self]
    have hh : (∑ y ∈ s, ((Function.update w x k y):ℂ)*((d:ℂ)/(a-y))^(n+1)) =
        ∑ y ∈ s, (w y:ℂ)*((d:ℂ)/(a-y))^(n+1) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Function.update_of_ne (show y ≠ x from fun h => hx (h ▸ hy))]
    rw [hh,div_pow]
    ring

theorem nearest (hF : Differentiable ℂ F) (h0 : F a ≠ 0)
    {z : ℂ} (hz : z ∈ ball (a:ℂ) R) (hz₀ : F z = 0) :
    ∃ d : ℝ, 0 < d ∧ d < R ∧ ∃ s : Finset ℂ, s.Nonempty ∧
      (∀ x, x ∈ s ↔ x ∈ closedBall (a:ℂ) d ∧ F x = 0) ∧
      ∀ x ∈ s, ‖(a:ℂ)-x‖ = d := by
  classical
  let S := closedBall (a:ℂ) R ∩ {x | F x = 0}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_eq hF.continuous continuous_const)
  have hzs : z ∈ S := ⟨ball_subset_closedBall hz,hz₀⟩
  obtain ⟨y,hy,hmin⟩ := hS.exists_isMinOn ⟨z,hzs⟩
    (show ContinuousOn (fun x => dist x (a:ℂ)) S by fun_prop)
  let d := dist y (a:ℂ)
  have hd : 0 < d := dist_pos.mpr (fun e => h0 (e ▸ (show F y = 0 from hy.2)))
  have hR : d < R := lt_of_le_of_lt (hmin hzs) (mem_ball.mp hz)
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hcod : F ⁻¹' ({0}ᶜ : Set ℂ) ∈ codiscreteWithin (closedBall (a:ℂ) d) :=
    codiscreteWithin_mono (subset_univ _) (ha.preimage_zero_mem_codiscrete h0)
  have hf := (isCompact_closedBall (a:ℂ) d).finite_sdiff_of_mem_codiscreteWithin hcod
  have hh (x : ℂ) : x ∈ hf.toFinset ↔ x ∈ closedBall (a:ℂ) d ∧ F x = 0 := by simp
  refine ⟨d,hd,hR,hf.toFinset,⟨y,(hh y).mpr ⟨mem_closedBall.mpr le_rfl,hy.2⟩⟩,hh,?_⟩
  intro x hx
  obtain ⟨hxd,hx0⟩ := (hh x).mp hx
  rw [← dist_eq_norm,dist_comm]
  exact (mem_closedBall.mp hxd).antisymm
    (hmin (show x ∈ S from ⟨closedBall_subset_closedBall hR.le hxd,hx0⟩))

theorem disk_of_batches {q : ℕ → ℝ} (hF : Differentiable ℂ F) (h0 : F a ≠ 0)
    (hs : Expansion F a q) (hb : Batches q R) :
    ∀ z ∈ ball (a:ℂ) R, F z ≠ 0 := by
  classical
  intro z hz hz₀
  obtain ⟨d,hd,hR,s,hne,hzero,hshell⟩ := nearest hF h0 hz hz₀
  obtain ⟨w,hw,ht⟩ := shell s (q:=fun n => (q n:ℂ)) hF h0 hd hzero hs
  let u := fun i : s => (d:ℂ)/((a:ℂ)-i.val)
  have hu (i : s) : ‖u i‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_of_nonneg hd.le,hshell i i.property,
      div_self hd.ne']
  have hw' (i : s) : 0 < (w i:ℝ) := by exact_mod_cast hw _ i.property
  have he : Nonempty s := hne.to_subtype
  apply no_inner_shell u hu (fun i => (w i:ℝ)) (fun i => (hw' i).le)
    (Finset.sum_pos (fun i _ => hw' i) Finset.univ_nonempty) hd hR _ hb
  have hlim := continuous_re.continuousAt.tendsto.comp (ht.comp
    (show Tendsto (fun n : ℕ => n-1) atTop atTop from tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m+1,fun n hn => by omega⟩))
  rw [Complex.zero_re] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, Nat.sub_add_cancel hn, Complex.add_re, Complex.re_sum,
    ← Complex.ofReal_pow,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im, zero_mul, sub_zero,u]
  exact congrArg (_ + ·) (Finset.sum_attach s (fun x => (w x:ℝ) * (((d:ℂ)/(a-x))^n).re)).symm

end FieldTarget.NewtonReview
#print axioms FieldTarget.NewtonReview.disk_of_batches

