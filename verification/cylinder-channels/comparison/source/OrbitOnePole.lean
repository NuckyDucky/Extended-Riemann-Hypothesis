import OrbitGaussUniform
import OrbitOneScale
import Batteries.Tactic.OpenPrivate

/-!
# A physical interval for each prescribed weighted test at J = 1

Adapt OrbitGaussUniform.uniform, retaining the variance of the actual
Gaussian from OrbitGaussRead. The weight is from OpenAI math,
Primes/Gaussian/Kernel, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The direction and H are fixed before choosing the test.
-/
namespace FieldTarget.OrbitGauss
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology
open OrbitSpread (scale_limit geometry)

open private widths margin from OrbitGaussUniform

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d J : ℕ} {ρ : ℂ}

theorem variance
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hJ : 0 < J) (hρ₀ : 1/2 + 51/(2*(J:ℝ)+100) < ρ.re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g k, 0 < k ∧ ∀ q : ℕ, 1 < q → ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m k H ∧ ∃ v : ℝ, 1 ≤ v ∧
          ∀ s ∈ H.carrier, log q / d + 2*((b:ℝ)/m) ≤
            ∑' p : Nat.Primes, w g p * (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
              weight (log q) v (log p.val - log (Xval b m) + log s) else 0) := by
  let D := 2*(J:ℝ)+100
  let cost := -1/2 + 51/D
  have hD : 0 < D := by unfold D; positivity
  let δ := min (1/2000) (1/D)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ < 1/1000 := (min_le_left ..).trans_lt (by norm_num)
  have hδD : δ ≤ 1/D := min_le_right ..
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
  have hcδ : c ≤ δ := hc'.trans (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hδ,hδ₁])
  have hρ : 1/2 < ρ.re := (lt_add_of_pos_right _ (show 0 < 51/(2*(J:ℝ)+100) by positivity)).trans hρ₀
  obtain ⟨g,z,hz₁,hz₂,hg,harg,lo,hi,gap,hlo,hwidth,hhi,hgap,hdom⟩ :=
    direction han hreal hc hcδ (he.trans_lt hB) hρ hρ₁ hpole hscore
  obtain ⟨S,hz,hS,hnz,hbox⟩ := boxes
    (G := Unit) (w := fun _ => w g) (r := fun _ => r g) (fun _ => han g)
    hδ hδ₁ hc hz₁ hz₂ ⟨(),hg⟩
  obtain ⟨a,H₀,F,hF,hbox'⟩ := hbox ()
  have hone : (1:ℂ) ∉ S := fun hy => by simpa using (hS 1 hy).2
  obtain ⟨L,ℓ,hL,hℓ,hwin⟩ := widths c z (κ := 1/2) (by norm_num) (by norm_num)
  obtain ⟨k,hk,hpack⟩ := OrbitPacking.pack hlo hwidth hL hℓ
  refine ⟨g,k,hk,fun q hq => ?_⟩
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨K,hK,hread⟩ := reading hbox' hF hone hδ hδ₁ hc hc' hq'
  let C (y : ℂ) := r g y * intervalFactor (log q) y
  have hne : C z ≠ 0 := mul_ne_zero hg (intervalFactor_ne_zero hq' hz₂)
  have hconj : C (conj z) = conj (C z) := by
    unfold C
    rw [map_mul,(han g).conj (hS z hz).1,intervalFactor_conj hq'.le]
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
    (scale_limit J).eventually hd,
    (scale_limit J).eventually ((tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2)),
    (scale_limit J).eventually
      ((tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (4*log q))),
    (scale_limit J).eventually (margin hB he (mul_nonneg hq'.le hK))] with b hb hm₁ hd hv hbuf hmargin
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
    exp (B*T) ≤ ∑ z ∈ S, (C z * Complex.exp (phase c T u z)).re
  have windows (t : ℝ) (ht : lo*T ≤ t) (ht' : t+L ≤ hi*T) :
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u := by
    obtain ⟨x,hx,hx',hw⟩ := hwin (C z) harg' T t
    refine ⟨x,hx,hx',fun u hu => ⟨((hu.2.trans hx').trans ht').trans
      (mul_le_mul_of_nonneg_right hhi.le hT.le),?_⟩⟩
    have hv' : u / T ∈ Icc lo hi :=
      ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
       (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
    obtain ⟨hl,hr⟩ := hdom _ hv'
    refine hd u hl (fun y hy => hr y (hS y hy).1 (hS y hy).2 ?_) (hw u hu)
    exact ⟨g,(hnz y hy).choose_spec⟩
  obtain ⟨H, hH, hgood⟩ := hpack b m T P (by omega) hm₁ hmT hhiT windows
  have hv' : 1 ≤ c*T := by linarith only [hv]
  refine ⟨H,hH,c*T,hv',?_⟩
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

open OrbitRescale (exponent pos physicalH)

/-- A single direction and a single regularity constant work for every
digit base. The one interval may depend on the finite weighted test. -/
theorem one_interval {A : ℕ}
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (ha : 2 ≤ A) (hcut : 1/2 + 51/(2*(exponent A 1 : ℝ)+100) < ρ.re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g k, 0 < k ∧ ∀ q : ℕ, 1 < q → ∀ᶠ t : ℕ in atTop,
      let M := t ^ exponent A 1
      ∃ H, RegularH t M k H ∧ RegularH (t^A) (t^A) (k / exponent A 1) H ∧
        ∀ (S : Finset ℝ) (a : ℝ → ℝ), (∀ s ∈ S, s ∈ H.carrier) →
          (∀ s ∈ S, 0 ≤ a s) → (∑ s ∈ S, a s) = 1 →
          ∃ L C : Band, RegularL (t^A) (t^A) q L C ∧ L.card = 1 ∧ C.card = 1 ∧
            log q / d + (t:ℝ)/M < ∑ s ∈ S, a s * C.weight (s / Xval (t^A) (t^A)) (w g) := by
  obtain ⟨g,k,hk,h⟩ := variance han hreal (pos ha) hcut hρ₁ hpole
  refine ⟨g,k,hk,fun q hq => ?_⟩
  filter_upwards [h q hq, OrbitOneRead.scaled hq ha, eventually_ge_atTop 1] with t h ht ht'
  obtain ⟨H,hH,v,hv,read⟩ := h
  have hp := physicalH ha (show 0 < 1 by decide) ht' hk hH
  rw [pow_one] at hp
  exact ⟨H,hH,hp,ht H v d (w g) hH.subset hv (han g).nonneg (han g).le read⟩

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitGauss.variance
#print axioms FieldTarget.OrbitGauss.one_interval
