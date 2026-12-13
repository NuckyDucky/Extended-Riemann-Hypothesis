import OrbitGaussBox
import OrbitGaussRead
import OrbitRescale

/-!
# Geometric selection from prime analytic data

This combines the selected contour bound with OrbitSpread and OrbitRescale's
scale geometry. The interval factor and weights are from OpenAI math,
Primes/Gaussian/Kernel, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. Only the chosen direction enters the final error estimate.
-/
namespace FieldTarget.OrbitGauss
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology
open OrbitSpread (scale_limit geometry)

private theorem surplus {A B δ : ℝ} (hAB : A < B) (he : -1/2 + 3*δ ≤ A)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      2 * exp (A*T) + C * exp ((-1/2 + 3*δ)*T) ≤ exp (B*T) := by
  have hl : Tendsto (fun T : ℝ => exp ((B-A)*T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hAB))
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop (2 + C))] with T ht hx
  refine ⟨ht,?_⟩
  have h := mul_le_mul_of_nonneg_right hx (exp_pos (A*T)).le
  rw [← exp_add,show (B-A)*T + A*T = B*T by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht.le)) hC]

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d J : ℕ} {ρ : ℂ}

/-- No smallness test on the scale parameter 50/(2J+100) is needed. -/
theorem geometric
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hJ : 0 < J) (hρ₀ : 1/2 + 51/(2*(J:ℝ)+100) < ρ.re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g) := by
  intro q hq
  let D := 2*(J:ℝ)+100
  let cost := -1/2 + 51/D
  have hD : 0 < D := by unfold D; positivity
  let δ := min (1/2000) (1/D)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ < 1/1000 := (min_le_left ..).trans_lt (by norm_num)
  have hδD : δ ≤ 1/D := min_le_right ..
  have hδρ : 1/2 + 10*δ < ρ.re := by
    change 1/2 + 51/D < ρ.re at hρ₀
    have h : 10*(1/D) ≤ 51/D := by field_simp; norm_num
    linarith only [hδD,hρ₀,h]
  have he : -1/2 + 3*δ ≤ cost := by
    have h : 3*(1/D) ≤ 51/D := by field_simp; norm_num
    unfold cost
    linarith only [hδD,h]
  have hcost : cost < ρ.re - 1 := by
    change 1/2 + 51/D < ρ.re at hρ₀
    unfold cost
    linarith only [hρ₀]
  obtain ⟨B,hB,hpoleB⟩ := exists_between hcost
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have h0 : B < score 0 ρ 0 := by simpa [score] using hpoleB
    exact (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioc 0 (δ^2/10^12) :=
    eventually_mem_set.mpr (Ioc_mem_nhdsGT (by positivity))
  obtain ⟨c,⟨hc,hc'⟩,hscore⟩ := (hn.and hnear).exists
  obtain ⟨S,hρS,hS,hnz,hbox⟩ := boxes han hδ hδ₁ hc
    (ρ := ρ) (by linarith only [hδ,hδρ]) hρ₁ hpole
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  let A := intervalFactor (log q)
  have hA (z) (hz : z ∈ S) : A z ≠ 0 := intervalFactor_ne_zero hq' (hS z hz).2
  have hAc (z : ℂ) (_hz : z ∈ S) : A (conj z) = conj (A z) :=
    intervalFactor_conj hq'.le z
  have hApos (z : ℂ) (_hz : z ∈ S) (him : z.im = 0) : 0 < (A z).re :=
    intervalFactor_pos hq' him
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := OrbitPositive.positive_windows hc hδ hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, (han g).conj (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have h := hreal z.re (hS z hz).1 (hS z hz).2
      simp only [he] at h
      have hAim : (A z).im = 0 := Complex.conj_eq_iff_im.mp (by
        rw [← hAc z hz, Complex.conj_eq_iff_im.mpr him])
      simp only [C, ← Finset.sum_mul, Complex.mul_re, hAim, mul_zero, sub_zero]
      exact mul_nonneg h (hApos z hz him).le)
  obtain ⟨g, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  obtain ⟨a,H₀,F,hF,hbox'⟩ := hbox g
  have hone : (1:ℂ) ∉ S := fun hz => by simpa using (hS 1 hz).2
  obtain ⟨K,hK,hread⟩ := reading hbox' hF hone hδ hδ₁ hc hc' hq'
  -- Pack the good windows into regular bands.
  obtain ⟨k, hk, hpack⟩ := OrbitPacking.pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 2, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd,
    (scale_limit J).eventually ((tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2)),
    (scale_limit J).eventually
      ((tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (4*log q))),
    (scale_limit J).eventually (surplus hB he (mul_nonneg hq'.le hK))] with b hb hm₁ hd hv hbuf hmargin
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hT,hgain⟩ := hmargin
  change 0 < T at hT
  change 2 ≤ c*T at hv
  change 4*log q ≤ δ*T at hbuf
  change 2 * exp (cost*T) + log q * K * exp ((-1/2 + 3*δ)*T) ≤ exp (B*T) at hgain
  obtain ⟨hscale,hcostT⟩ := geometry J b
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast show 0 < b by omega
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hlog : 0 < log b := log_pos (by exact_mod_cast show 1 < b by omega)
  have hmT : log m ≤ T := by
    change log b - log m = (-1/2 + 51/D)*T at hcostT
    change 1/D*T = log b at hscale
    have hp : 51/D*T = 51*log b := by rw [← hscale]; ring
    linarith only [hcostT,hlog,hT,hp]
  have hδT : δ*T ≤ log b := (mul_le_mul_of_nonneg_right hδD hT.le).trans_eq hscale
  have hhiT : hi*T ≤ log b := (mul_le_mul_of_nonneg_right hhi.le hT.le).trans hδT
  let P (u : ℝ) := u ≤ δ*T ∧
    exp (B*T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re
  have windows (t : ℝ) (ht : lo*T ≤ t) (ht' : t+L ≤ hi*T) :
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u := by
    obtain ⟨x,hx,hx',hw⟩ := hd t ht ht'
    exact ⟨x,hx,hx',fun u hu => ⟨((hu.2.trans hx').trans ht').trans
      (mul_le_mul_of_nonneg_right hhi.le hT.le),hw u hu⟩⟩
  obtain ⟨H, hH, hgood⟩ := hpack b m T P (by omega) hm₁ hmT hhiT windows
  have hv' : 1 ≤ c*T := by linarith only [hv]
  refine ⟨H,hH,weight (log q) (c*T),weight_nonneg hq'.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv' (log q) x y)).2,
    weight_periodic_sum hq'.le (lt_of_lt_of_le zero_lt_one hv'),?_⟩
  intro s hs
  obtain ⟨⟨hs₀,_⟩,hslog,hsum⟩ := hgood s hs
  have hbound := hread T hv hbuf (log s) (log b / 2) hs₀ hslog (by linarith only [hδT])
  refine le_trans ?_ (sub_le_iff_le_add.mpr hbound)
  have hmain : r g 1 = 1 / (d : ℂ) := by simpa using (han g).boundary 1 (by simp)
  have hratio : exp (cost*T) = (b:ℝ)/m := by
    rw [← show log b - log m = cost*T from hcostT, ← log_div hb₀.ne' hm₀.ne',
      exp_log (div_pos hb₀ hm₀)]
  rw [hratio] at hgain
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hgain.trans hsum))

open OrbitRescale (exponent pos SmoothedAt window read)

variable {A : ℕ}

theorem spread
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (ha : 2 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (J q : ℕ) (hq : 1 < q) :
    ∃ g c, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      let m' := t ^ exponent A J
      ∃ H, RegularH t m' c H ∧ Smoothed t m' q H d (w g) ∧
        H.carrier ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) ∧
        SmoothedAt (Xval (t^A) ((t^A)^J)) (log t / 2)
          ((((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1))) q H d (w g) := by
  obtain ⟨g,c,hc,hs⟩ := geometric han hreal
    (pos ha) (hcut J) hρ₁ hpole q hq
  refine ⟨g,c,hc,?_⟩
  filter_upwards [hs, eventually_ge_atTop 1] with t h ht
  obtain ⟨H,hreg,hread⟩ := h
  exact ⟨H,hreg,hread,hreg.subset.trans (window ha ht),(read ha J ht q H d (w g)).mp hread⟩

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitGauss.geometric
#print axioms FieldTarget.OrbitGauss.spread
