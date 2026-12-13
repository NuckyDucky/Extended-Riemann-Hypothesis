import Batteries.Tactic.OpenPrivate
import AxisGaussianPass
import AxisColor
import OrbitGaussBox
import OrbitGaussRead
import OrbitRescale
import OrbitLeader
import OrbitSignal
import OrbitGaussUniform

/-!
# One analytic reading for every direction in an embedded layer

Use a single box for the arithmetic mean. The finite positive readings
pass to a common list of polynomials. Packing their sign intervals selects
one direction on a regular family at each sufficiently large base.

The Gaussian and scale interfaces are from OpenAI math, Primes/Gaussian
and Primes/Scale at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The estimates here build on OrbitGaussUniform.
-/
namespace FieldTarget.AxisMean
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology OrbitGauss
open OrbitSpread (scale_limit geometry)
open private widths from OrbitGaussUniform

private theorem margin {A B δ : ℝ} (hAB : A < B) (he : -1/2 + 3*δ ≤ A)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      6 * exp (A*T) + C * exp ((-1/2 + 3*δ)*T) ≤ exp (B*T) := by
  have hl : Tendsto (fun T : ℝ => exp ((B-A)*T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hAB))
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop (6 + C))] with T ht hx
  refine ⟨ht,?_⟩
  have h := mul_le_mul_of_nonneg_right hx (exp_pos (A*T)).le
  rw [← exp_add,show (B-A)*T + A*T = B*T by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht.le)) hC]

variable {G : Type} [Fintype G] [Nonempty G] {w : G → Nat.Primes → ℝ} {r : ℂ → ℂ}
  {d J : ℕ} {ρ : ℂ}

theorem select
    (h0 : ∀ g p, 0 ≤ w g p) (h1 : ∀ g p, w g p ≤ log p.val / p.val)
    (han : PrimeAnalytic (fun p => (∑ g, w g p) / Fintype.card G) r d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (r x).re)
    (hJ : 0 < J) (hρ₀ : 1/2 + 51/(2*(J:ℝ)+100) < ρ.re)
    (hρ₁ : ρ.re < 1) (hpole : r ρ ≠ 0) :
    ∃ k, 0 < k ∧ ∀ q : ℕ, 1 < q → ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ g H, RegularH b m k H ∧ Smoothed b m q H d (w g) := by
  classical
  let D := 2*(J:ℝ)+100
  let cost := -1/2 + 51/D
  have hD : 0 < D := by unfold D; positivity
  let δ := min (1/2000) ((1/D)/8)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ < 1/1000 := (min_le_left ..).trans_lt (by norm_num)
  have htiny : δ ≤ (1/D)/8 := min_le_right ..
  have hδD : δ ≤ 1/D := by linarith only [htiny,hδ]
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
  have hρ : 1/2 + δ < ρ.re := by
    change 1/2 + 51/D < ρ.re at hρ₀
    linarith only [hρ₀,hδD,show 0 < 1/D by positivity,show 51/D = 51*(1/D) by ring]
  obtain ⟨S,hρS,hS,hnz,hbox⟩ := boxes
    (G := Unit) (w := fun _ p => (∑ g, w g p) / Fintype.card G) (r := fun _ => r)
    (fun _ => han) hδ hδ₁ hc hρ hρ₁ ⟨(),hpole⟩
  obtain ⟨z,hz,lo,hi,gap,hlo,hwidth,hhi,hgap,hdom⟩ := OrbitLeader.leading_score hc hδ hρS hscore
  obtain ⟨hz₁,hz₂⟩ := hS z hz
  obtain ⟨_,hg⟩ := hnz z hz
  have harg (him : z.im = 0) : (r z).arg = 0 := by
    have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    exact Complex.arg_eq_zero_iff.mpr ⟨by simpa only [he] using hreal z.re hz₁ hz₂,
      Complex.conj_eq_iff_im.mp (by rw [← han.conj hz₁, Complex.conj_eq_iff_im.mpr him])⟩
  obtain ⟨a,H₀,F,hF,hbox'⟩ := hbox ()
  have hone : (1:ℂ) ∉ S := fun hy => by simpa using (hS 1 hy).2
  obtain ⟨C₀,hC₀,hpass⟩ := AxisGaussian.pass w h0 h1 hc
  obtain ⟨L,ℓ,hL,hℓ,hwin⟩ : ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ,
      (z.im = 0 → A.arg = 0) → ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1/2 ≤ cos (A.arg + (phase c T u z).im) :=
    widths c z (κ := 1/2) (by norm_num) (by norm_num)
  obtain ⟨k,hk,hpack⟩ := AxisColor.pack G hlo hwidth hL hℓ hC₀
  refine ⟨k,hk,fun q hq => ?_⟩
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨K,hK,hread⟩ := reading hbox' hF hone hδ hδ₁ hc hc' hq'
  let C (y : ℂ) := r y * intervalFactor (log q) y
  have hne : C z ≠ 0 := mul_ne_zero hg (intervalFactor_ne_zero hq' hz₂)
  have hconj : C (conj z) = conj (C z) := by
    unfold C
    rw [map_mul,han.conj (hS z hz).1,intervalFactor_conj hq'.le]
  have harg' (him : z.im = 0) : (C z).arg = 0 := by
    have hi : (C z).im = 0 := Complex.conj_eq_iff_im.mp
      (by rw [← hconj,Complex.conj_eq_iff_im.mpr him])
    obtain ⟨hre,him'⟩ := Complex.arg_eq_zero_iff.mp (harg him)
    refine Complex.arg_eq_zero_iff.mpr ⟨?_,hi⟩
    simp only [C,Complex.mul_re,him',zero_mul,sub_zero]
    exact mul_nonneg hre (intervalFactor_pos hq' him).le
  have hd := OrbitPhase.sum_lower_bound (c := c) (B := B) hz C hne hconj hgap
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 2, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hpass,
    (scale_limit J).eventually ((tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2)),
    (scale_limit J).eventually
      ((tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (4*log q))),
    (scale_limit J).eventually (margin hB he (mul_nonneg hq'.le hK))] with b hb hm₁ hd proj hv hbuf hmargin
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hT,hgain⟩ := hmargin
  change 0 < T at hT
  change 2 ≤ c*T at hv
  change 4*log q ≤ δ*T at hbuf
  change 6 * exp (cost*T) + log q * K * exp ((-1/2 + 3*δ)*T) ≤ exp (B*T) at hgain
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
  have hratio : exp (cost*T) = (b:ℝ)/m := by
    rw [← show log b - log m = cost*T from hcostT, ← log_div hb₀.ne' hm₀.ne',
      exp_log (div_pos hb₀ hm₀)]
  rw [hratio] at hgain
  have hsmall : exp (-T) ≤ (b:ℝ)/m := by
    rw [← hratio, exp_le_exp]
    change log b - log m = cost*T at hcostT
    linarith only [hcostT,hmT,hlog]
  have hthin : 3 * (δ*T) ≤ log b / 2 := by
    have h := mul_le_mul_of_nonneg_right htiny hT.le
    change 1/D*T = log b at hscale
    linarith only [h,hscale,hlog]
  have hδT' : 2 * (δ*T) ≤ T := by
    linarith only [mul_lt_mul_of_pos_right hδ₁ hT,hT]
  obtain ⟨Q,hdeg,hQ⟩ := proj (log q) (δ*T) (log b/2) (log q/d) ((b:ℝ)/m)
    hq'.le (by linarith only [hbuf,hδT',hT]) (mul_pos hδ hT) hδT' hthin hsmall
  have hmain : r 1 = 1 / (d : ℂ) := by simpa using han.boundary 1 (by simp)
  have hmain' : log q / d = log q * (r 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  have windows (t : ℝ) (ht : lo*T ≤ t) (ht' : t+L ≤ hi*T) :
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), ∃ g, 0 < (Q g).eval u := by
    obtain ⟨x,hx,hx',hw⟩ := hwin (C z) harg' T t
    refine ⟨x,hx,hx',fun u hu => ?_⟩
    have hlow := (ht.trans hx).trans hu.1
    have hhigh := (hu.2.trans hx').trans ht'
    have hu₀ := (mul_pos hlo hT).le.trans hlow
    have huδ := hhigh.trans (mul_le_mul_of_nonneg_right hhi.le hT.le)
    apply (hQ u hu₀ huδ).1
    have hbound := hread T hv hbuf u (δ*T/2) hu₀ huδ le_rfl
    obtain ⟨hl,hr⟩ := hdom (u/T) ⟨(le_div_iff₀ hT).mpr hlow,(div_le_iff₀ hT).mpr hhigh⟩
    have hsum := hd u hl hr (hw u hu)
    refine le_trans ?_ (sub_le_iff_le_add.mpr hbound)
    rw [hmain', add_sub_assoc]
    exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hgain.trans hsum))
  obtain ⟨g,H,hH,hgood⟩ := hpack b m T Q (by omega) hm₁ hmT hhiT hdeg windows
  have hv' : 1 ≤ c*T := by linarith only [hv]
  refine ⟨g,H,hH,weight (log q) (c*T),weight_nonneg hq'.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv' (log q) x y)).2,
    weight_periodic_sum hq'.le (lt_of_lt_of_le zero_lt_one hv'),?_⟩
  intro t ht
  obtain ⟨⟨hl,hu⟩,hpos⟩ := hgood t ht
  exact (hQ _ ((mul_pos hlo hT).le.trans hl)
    (hu.trans (mul_le_mul_of_nonneg_right hhi.le hT.le))).2 g hpos

end FieldTarget.AxisMean

#print axioms FieldTarget.AxisMean.select
