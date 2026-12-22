import XiWindow

/-! Entire weights on logarithmic derivatives. Factor out each nearest zero,
adding a divided difference to the analytic remainder. -/
noncomputable section
namespace FieldTarget.NewtonReview.Weighted
open Metric Filter Topology Complex Set Newton Xi
open SquareTest SquareTest.SpectralReview NumberField ArtinPrimitiveRootsConjecture
set_option maxHeartbeats 900000
variable {F : ℂ → ℂ} {a d : ℝ}

structure Weight where
  L : ℂ → ℂ
  regular : ∀ s : ℂ, AnalyticAt ℂ L s
  nonzero : ∀ s : ℂ, 0 < s.re → s.re < 1 → L s ≠ 0
  real : ∀ s : ℂ, 0 < s.re → s.re < 1 → s.im = 0 → 0 ≤ (L s).re

variable (p : Weight)
def Series (F b : ℂ → ℂ) (a : ℝ) (q : ℕ → ℂ) : Prop :=
  ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => q n*z^n) (p.L (a-z)*logDeriv F (a-z)+b (a-z))

theorem remove (x : ℂ) (k : ℕ) (G : ℂ → ℂ)
    (he : F = fun z => (z-x)^k * G z)
    (hG : Differentiable ℂ G) (hx : (a:ℂ)-x ≠ 0) (hG₀ : G a ≠ 0)
    (b : ℂ → ℂ) (q : ℕ → ℂ) (hs : Series p F b a q) :
    Series p G (fun z => b z + k * dslope p.L x z) a
      (fun n => q n - (k*p.L x)/((a:ℂ)-x)^(n+1)) := by
  have hl (s : ℂ) (hn : s-x ≠ 0) (hg : G s ≠ 0) :
      logDeriv F s = k/(s-x)+logDeriv G s := by
    rw [he,logDeriv_fun_mul (f:=fun w : ℂ => (w-x)^k) (g:=G) s (pow_ne_zero k hn) hg
      (by fun_prop) (hG _)]
    have hd := (hasDerivAt_id' s).sub_const x
    rw [show (fun w : ℂ => (w-x)^k) = (fun w => (w-x)^(k:ℤ)) by simp,
      logDeriv_fun_zpow hd.differentiableAt,logDeriv_apply,hd.deriv]
    simp only [Int.cast_natCast]; ring
  have h1 (s : ℂ) (hn : s-x ≠ 0) (hg : G s ≠ 0) :
      p.L s * logDeriv F s + b s - (k/(s-x))*p.L x =
      p.L s * logDeriv G s + (b s + k * dslope p.L x s) := by
    rw [dslope_of_ne _ (sub_ne_zero.mp hn),slope_def_field,hl s hn hg]
    field_simp
    ring
  have hg : ContinuousAt (fun z : ℂ => G (a-z)) 0 := hG.continuous.continuousAt.comp
    (by fun_prop : ContinuousAt (fun z : ℂ => (a:ℂ)-z) 0)
  have ht : ContinuousAt (fun z : ℂ => (a:ℂ)-z) 0 := by fun_prop
  filter_upwards [hs,shifted_geom hx k,hg.eventually_ne (by simpa using hG₀ : G (a-0) ≠ 0),
    ht.eventually_ne (by simpa using sub_ne_zero.mp hx : (a:ℂ)-0 ≠ x)]
      with z hz hz' hg' hnx
  have hp := hz.sub (hz'.mul_right (p.L x))
  rw [show (a:ℂ)-x-z=a-z-x by ring, h1 _ (sub_ne_zero.mpr hnx) hg'] at hp
  exact hp.congr_fun (fun n => by ring)

theorem empty (q : ℕ → ℂ) (b : ℂ → ℂ) (hb : ∀ s, AnalyticAt ℂ b s) (hF : Differentiable ℂ F)
    (hd : 0 < d) (ha : d < a) (hne : ∀ z ∈ closedBall (a:ℂ) d, F z ≠ 0)
    (hs : Series p F b a q) :
    Tendsto (fun n => (d:ℂ)^(n+1) * q n) atTop (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := expand_closed hF.continuous hd hne
  let L : ℂ → ℂ := fun z => p.L (a-z)*logDeriv F (a-z) + b (a-z)
  have hdif : DifferentiableOn ℂ L (ball 0 (min r a)) := by
    intro z hz
    have hzn : ‖z‖ < min r a := by simpa only [mem_ball,dist_zero_right] using hz
    have hin : (a:ℂ)-z ∈ ball (a:ℂ) r := by
      simpa only [mem_ball,dist_eq_norm,show (a:ℂ)-z-a = -z by ring,norm_neg] using
        (lt_min_iff.mp hzn).1
    have hl : AnalyticAt ℂ (logDeriv F) (a-z) :=
      (hF.deriv.analyticAt _).div (hF.analyticAt _) (h _ hin)
    have ht := (hasDerivAt_id' z).const_sub (a:ℂ)
    exact ((((p.regular _).mul hl).add (hb _)).differentiableAt.comp z
      ht.differentiableAt).differentiableWithinAt
  have hz : (d:ℂ) ∈ ball (0:ℂ) (min r a) := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hd.le]; exact lt_min hr ha
  have hq := (from_series (L:=L) (c:=q) hs).2
  have ht := (sum_on_ball hdif hz).summable.tendsto_atTop_zero.const_mul (d:ℂ)
  rw [mul_zero] at ht
  exact ht.congr' (.of_forall fun n => by rw [hq]; ring)
theorem packet (s : Finset ℂ) {q : ℕ → ℂ} (hF : Differentiable ℂ F)
    (h0 : F a ≠ 0) (hd : 0 < d) (hda : d < a) (b : ℂ → ℂ) (hb : ∀ s, AnalyticAt ℂ b s)
    (hzero : ∀ z, z ∈ s ↔ z ∈ closedBall (a:ℂ) d ∧ F z = 0)
    (hs : Series p F b a q) :
    ∃ w : ℂ → ℕ, (∀ x ∈ s, 0 < w x) ∧ Tendsto (fun n : ℕ =>
      (d:ℂ)^(n+1) * q n - ∑ x ∈ s, ((w x:ℂ)*p.L x) * ((d:ℂ)/(a-x))^(n+1)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing F q b with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    simp only [Finset.sum_empty, sub_zero]
    exact Weighted.empty p q b hb hF hd hda (fun z hz he => Finset.notMem_empty z ((hzero z).mpr ⟨hz,he⟩)) hs
  | @insert x s hx ih =>
    have hx0 := ((hzero x).mp (Finset.mem_insert_self _ _)).2
    obtain ⟨k,G,hk,hG,hgx,he⟩ := remove_zero hF h0 hx0
    have hax : (a:ℂ)-x ≠ 0 := sub_ne_zero.mpr (fun h => h0 (h ▸ hx0))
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
    obtain ⟨w,hw,ht⟩ := ih hG hg0 (fun z => b z + k * dslope p.L x z)
      (fun s => (hb s).add (analyticAt_const.mul ((p.regular s).dslope x))) hgzero
      (Weighted.remove p x k G he hG hax hg0 b q hs)
    refine ⟨Function.update w x k,?_,?_⟩
    · intro y hy
      by_cases h : y = x
      · simpa [h] using hk
      simpa [h] using hw y ((Finset.mem_insert.mp hy).resolve_left h)
    apply ht.congr' (.of_forall fun n => ?_)
    rw [Finset.sum_insert hx,Function.update_self]
    have hh : (∑ y ∈ s, (((Function.update w x k y):ℂ)*p.L y)*((d:ℂ)/(a-y))^(n+1)) =
        ∑ y ∈ s, ((w y:ℂ)*p.L y)*((d:ℂ)/(a-y))^(n+1) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Function.update_of_ne (show y ≠ x from fun h => hx (h ▸ hy))]
    rw [hh,div_pow]
    ring


theorem disk {b : ℂ → ℂ} (hbreg : ∀ s, AnalyticAt ℂ b s) {F : ℂ → ℂ} {a R : ℝ} (ha : 1 < a) (hr : R < a)
    (hF : Differentiable ℂ F) (hright : ∀ z : ℂ, 1 ≤ z.re → F z ≠ 0)
    (q : ℕ → ℝ) (hs : Series p F b a (fun n => (q n:ℂ))) (hb : Readings q R) :
    ∀ z ∈ ball (a:ℂ) R, F z ≠ 0 := by
  classical
  intro z hz hz₀
  have h0 := hright (a:ℂ) (by simpa using ha.le)
  obtain ⟨d,hd,hR,s,hne,hzero,hshell⟩ := nearest hF h0 hz hz₀
  obtain ⟨w,hw,ht⟩ := Weighted.packet p s hF h0 hd (hR.trans hr) b hbreg hzero hs
  let u := fun i : s => (d:ℂ)/((a:ℂ)-i.val)
  let c := fun i : s => (w i:ℂ)*p.L i.val
  have hu (i : s) : ‖u i‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_of_nonneg hd.le,hshell i i.property,div_self hd.ne']
  have hi : Function.Injective u := by
    intro i j h
    simp only [u,div_eq_mul_inv] at h
    have e := mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne') h
    exact Subtype.ext (sub_right_injective (inv_inj.mp e))
  have bounds (i : s) : 0 < i.val.re ∧ i.val.re < 1 := by
    have h := Complex.re_le_norm ((a:ℂ)-i.val)
    rw [hshell _ i.property,Complex.sub_re,Complex.ofReal_re] at h
    exact ⟨by linarith,lt_of_not_ge (fun he => hright _ he ((hzero _).mp i.property).2)⟩
  have hc (i : s) (hi' : u i = 1) : 0 ≤ (c i).re := by
    obtain ⟨hp,hl⟩ := bounds i
    have hne' : (a:ℂ)-i.val ≠ 0 := by
      have h := hshell i i.property
      intro eq
      rw [eq, norm_zero] at h
      linarith
    have he := (div_eq_one_iff_eq hne').mp hi'
    have him := congrArg Complex.im he
    simp at him
    simpa [c,Complex.mul_re] using
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (w i)) (p.real i hp hl him)
  have hn (i : s) : c i ≠ 0 := by
    obtain ⟨hp,hl⟩ := bounds i
    exact mul_ne_zero (by exact_mod_cast (hw _ i.property).ne') (p.nonzero i hp hl)
  obtain ⟨k,hk,hb'⟩ := hb
  have hkj (j : ℕ) : Tendsto (fun n => k n+j) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hk
  have : Nonempty s := hne.to_subtype
  apply noPacket u c hi hu hc hn (fun m => d^(m+1)*q m) k
  · intro j
    obtain ⟨A,hA⟩ := hb' j
    exact scale hd hR _ (hkj j) A hA
  · intro j
    apply (ht.comp (hkj j)).congr' (.of_forall fun n => ?_)
    simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_pow,c,u]
    rw [← Finset.sum_attach s]
    rfl

#print axioms disk

open DedekindZetaZeroFree.AbelianQuotient
variable (K : Type) [Field K] [NumberField K]

def Criterion (b : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ z : ℂ, 1 < z.re → F z = (z-1)*dedekindZeta K z) ∧
    ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ L : ℝ, ∃ a : ℝ, L < a ∧
      ∃ q : ℕ → ℝ, Series p F b a (fun n => (q n:ℂ)) ∧ Readings q (a-θ)

theorem field (b : ℂ → ℂ) (hbreg : ∀ s, AnalyticAt ℂ b s) (hm : Criterion p K b) : DedekindZetaRH K := by
  obtain ⟨F,hF,he,h⟩ := hm
  have outside (z : ℂ) (hl : 1/2 < z.re) : F z ≠ 0 := by
    by_cases hu : 1 ≤ z.re
    · exact PrimeEdge.closed_right K hF he hu
    let θ := (1/2+z.re)/2
    have ht : 1/2 < θ := by dsimp [θ]; linarith
    have ht' : θ < z.re := by dsimp [θ]; linarith
    obtain ⟨a,ha,q,hs,hb⟩ := h θ ht (by linarith)
      (max 1 ((z.re^2+z.im^2)/(2*(z.re-θ))))
    obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp ha
    have ha₃ := (div_lt_iff₀ (by linarith : 0 < 2*(z.re-θ))).mp ha₂
    apply Weighted.disk p hbreg ha₁ (by linarith : a-θ < a) hF (fun _ h' => PrimeEdge.closed_right K hF he h') q hs hb z
    rw [mem_ball,Complex.dist_eq_re_im,Complex.ofReal_re,Complex.ofReal_im,
      Real.sqrt_lt (by nlinarith)]
    all_goals nlinarith [sq_nonneg θ]
  apply (PaintBlock.entire_iff_field K).mp
  refine ⟨F,hF,he,?_⟩
  intro s hp hz
  rcases lt_trichotomy s.re (1/2) with hs | hs | hs
  · have hz' : mixedThetaEntireReading K s = 0 := by
      have e := mixedTheta_completion_eq_sub K (PaintBlock.remove_at_one K hF he) s hp (by linarith)
      change s*(1-s)*(dedekindGammaFactor K s * (F s / (s-1))) =
        mixedThetaEntireReading K s at e
      rw [← e]
      simp [hz]
    have hr : mixedThetaEntireReading K (1-s) = 0 := by
      rw [factorD] at hz' ⊢
      dsimp only at hz' ⊢
      rw [show (1-s-1/2)^2=(s-1/2)^2 by ring]
      exact hz'
    have hc := congrFun (completion K hF he) (1-s)
    have hright : 1/2 < (1-s).re := by simp; linarith
    have hn : 1-s ≠ 0 := by intro eq; simp [eq] at hright; norm_num at hright
    exact (mul_ne_zero (neg_ne_zero.mpr hn) (outside (1-s) hright)
       (hc.symm.trans (by simp [hr]))).elim
  · exact hs
  · exact (outside s hs hz).elim

#print axioms packet
#print axioms field
end FieldTarget.NewtonReview.Weighted
end
