import OrbitPacking
import OrbitGaussBox
import OrbitGaussRead
import OrbitLeader
import OrbitSignal

/-!
From a pole in the indicated open strip to a family of regular intervals.
The time origin is translated in both variables. All widths and regularity
constants are chosen before the base q. The contour argument adapts
FieldTarget.AxisMean.select, AxisMean.lean SHA-256 7dc975ae03c5488f652ad81910ae2602dd4e21021a27ce68a516b32439a9f373.
The single reading lets us pack the arcs directly, with no polynomial approximation.
The selection and Gaussian interfaces are from OpenAI math, Primes/Select
and Primes/Gaussian, version 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace PrimeOrb.Continuous.Shift
open FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology FieldTarget.OrbitGauss
set_option maxHeartbeats 1600000
set_option maxRecDepth 6100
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

/- Adapted from OrbitGaussUniform.lean, SHA-256 41d2b526d4eb2744327009278f0ce86d637ff6868ddce08a40e5843d6960f40d -/
private theorem widths (c : ℝ) (z : ℂ)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ, (z.im = 0 → A.arg = 0) →
      ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), κ ≤ cos (A.arg + (phase c T u z).im) := by
  by_cases hz : z.im = 0
  · refine ⟨1,1,one_pos,one_pos,fun A harg T t => ⟨t,le_rfl,le_rfl,fun u _ => ?_⟩⟩
    simpa [phase, harg hz, hz, pow_two] using hκ1.le
  have hα := arccos_pos.mpr hκ1
  have hp := arccos_lt_pi_div_two.mpr hκ
  have hf := abs_pos.mpr hz
  refine ⟨2*π/|z.im| + 2*(arccos κ/|z.im|), 2*(arccos κ/|z.im|),
    by positivity, by positivity, fun A _ T t => ?_⟩
  obtain ⟨x,hl,hu,h⟩ := OrbitPhase.arc hz hα hp (A.arg + (phase c T 0 z).im) t
  refine ⟨x,hl,hu,fun u hmem => ?_⟩
  have hlin : A.arg + (phase c T u z).im =
      A.arg + (phase c T 0 z).im - z.im*u := by simp [phase]; ring
  rw [hlin]
  simpa only [cos_arccos (by linarith : -1 ≤ κ) hκ1.le] using h u hmem


def Read (q d : ℕ) (w : Nat.Primes → ℝ) (T u V : ℝ) (W : ℝ → ℝ) (E : ℝ) : Prop :=
  log q / d + 6*E ≤ ∑' p : Nat.Primes, w p * (if |log p.val - T + u| ≤ V
    then W (log p.val - T + u) else 0)

theorem high {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ} {ρ : ℂ} {A α σ : ℝ}
    (han : PrimeAnalytic w r d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (r x).re)
    (hρ₁ : ρ.re < 1) (hpole : r ρ ≠ 0)
    (ha : -1/2 < A) (hcost : A < ρ.re-1)
    (hα : 0 ≤ α) (hσ : 0 < σ) :
    ∃ k > 0, ∀ q : ℕ, 1 < q → ∀ᶠ T : ℝ in atTop,
      ∀ b m : ℕ, 1 ≤ b → 1/k ≤ log m → log m ≤ T → (α+σ)*T ≤ log b →
        ∃ (H : Band) (W : ℝ → ℝ), RegularH b m k H ∧
          (∀ z, 0 ≤ W z) ∧ (∀ x y, W x ≤ W y + |x-y|) ∧
          (∀ z (s : Finset ℤ), ∑ j ∈ s, W (z+j*log q) ≤ 1) ∧
          ∀ s ∈ H.carrier, Read q d w T (log s-α*T) (σ*T) W (exp (A*T)) := by
  classical
  let δ := min σ (min (1/2000) ((A+1/2)/4))
  have hδ : 0 < δ := by
    have : 0 < A+1/2 := by linarith
    unfold δ
    positivity
  have hδσ : δ ≤ σ := min_le_left ..
  have hδ₁ : δ < 1/1000 :=
    ((min_le_right ..).trans (min_le_left ..)).trans_lt (by norm_num)
  have he : -1/2 + 3*δ ≤ A := by
    have le : δ ≤ (A+1/2)/4 := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨B,hB,hpoleB⟩ := exists_between hcost
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have h0 : B < score 0 ρ 0 := by simpa [score] using hpoleB
    exact (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioc 0 (δ^2/10^12) :=
    eventually_mem_set.mpr (Ioc_mem_nhdsGT (by positivity))
  obtain ⟨c,⟨hc,hc'⟩,hscore⟩ := (hn.and hnear).exists
  have hρ : 1/2 + δ < ρ.re := by linarith
  obtain ⟨S,hρS,hS,hnz,hbox⟩ := boxes
    (G := Unit) (w := fun _ => w) (r := fun _ => r)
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
  obtain ⟨L,ℓ,hL,hℓ,hwin⟩ : ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ,
      (z.im = 0 → A.arg = 0) → ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1/2 ≤ cos (A.arg + (phase c T u z).im) :=
    widths c z (κ := 1/2) (by norm_num) (by norm_num)
  obtain ⟨k,hk,hpack⟩ := OrbitPacking.pack (lo := lo+α) (hi := hi+α)
    (by linarith) (by linarith) hL hℓ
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
  filter_upwards [hd, (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (4*log q)),
    margin hB he (mul_nonneg hq'.le hK)] with T hd hv hbuf hmargin
  intro b m hb hm hmT hZ
  obtain ⟨hT,hgain⟩ := hmargin
  change 2 ≤ c*T at hv
  change 4*log q ≤ δ*T at hbuf
  have hmain : r 1 = 1 / (d : ℂ) := by simpa using han.boundary 1 (by simp)
  have hmain' : log q / d = log q * (r 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  let P (t : ℝ) := Read q d w T (t-α*T) (σ*T) (weight (log q) (c*T)) (exp (A*T))
  have windows (t : ℝ) (ht : (lo+α)*T ≤ t) (ht' : t+L ≤ (hi+α)*T) :
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ v ∈ Icc x (x + ℓ), P v := by
    obtain ⟨x,hx,hx',hw⟩ := hwin (C z) harg' T (t-α*T)
    refine ⟨x+α*T,by linarith only [hx],by linarith only [hx'],fun v pv => ?_⟩
    let u := v-α*T
    have hu : u ∈ Icc x (x+ℓ) :=
      ⟨by unfold u; linarith only [pv.1],by unfold u; linarith only [pv.2]⟩
    have hlow : lo*T ≤ u := by linarith only [ht,hx,hu.1]
    have hhigh : u ≤ hi*T := by linarith only [ht',hx',hu.2]
    have hu₀ := (mul_pos hlo hT).le.trans hlow
    have huδ := hhigh.trans (mul_le_mul_of_nonneg_right hhi.le hT.le)
    have hr : δ*T/2 ≤ σ*T := by
      linarith only [mul_le_mul_of_nonneg_right hδσ hT.le,mul_pos hδ hT]
    have hbound := hread T hv hbuf u (σ*T) hu₀ huδ hr
    obtain ⟨hl,hr⟩ := hdom (u/T) ⟨(le_div_iff₀ hT).mpr hlow,(div_le_iff₀ hT).mpr hhigh⟩
    have hsum := hd u hl hr (hw u hu)
    unfold P Read
    refine le_trans ?_ (sub_le_iff_le_add.mpr hbound)
    rw [hmain', add_sub_assoc]
    exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hgain.trans hsum))
  have hr : (hi+α)*T ≤ log b := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hT.le) hZ
    linarith only [hhi,hδσ]
  obtain ⟨H,hreg,hgood⟩ := hpack b m T P hb hm hmT hr windows
  have hv' : 1 ≤ c*T := by linarith
  refine ⟨H, weight (log q) (c*T), hreg, weight_nonneg hq'.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv' (log q) x y)).2,
    weight_periodic_sum hq'.le (lt_of_lt_of_le zero_lt_one hv'),?_⟩
  exact fun s hs => (hgood s hs).2

end PrimeOrb.Continuous.Shift

#print axioms PrimeOrb.Continuous.Shift.high
