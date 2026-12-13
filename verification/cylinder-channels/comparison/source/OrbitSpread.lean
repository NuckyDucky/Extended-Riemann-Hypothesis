import OrbitPositive
import OrbitPacking
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement

/-!
# Selecting a positive family at a fixed exponent

Adapted from PositiveSelection and OpenAI math, Primes/Select/Proof and
Primes/Select/Statement, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. We choose the Gaussian tolerance independently of the exponent.
The exact cost of the requested prime excess is determined by the logarithm
of b/m, and a strict surplus over this cost absorbs the fixed factor.
-/
namespace FieldTarget.OrbitSpread
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open scoped ComplexConjugate
open Filter Real Set Topology

noncomputable section
def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)

lemma delta_pos (J : ℕ) : 0 < delta J := by
  unfold delta
  positivity

lemma delta_limit : Tendsto delta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma scale_limit (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b ^ J))) atTop atTop := by
  refine tendsto_log_atTop.comp ?_
  simpa only [Function.comp_def, Xval, Nat.cast_pow, ← pow_mul, ← pow_add] using
    (tendsto_pow_atTop (α := ℝ) (show J * 2 + 100 ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop


/-- Exact normalized exponent for the excess and the dilation interval. -/
theorem geometry (J b : ℕ) :
    let m := b ^ J
    let T := log (Xval b m)
    1 / (2*(J:ℝ)+100) * T = log b ∧
      log b - log m = (-1/2 + 51/(2*(J:ℝ)+100)) * T := by
  simp only [Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  constructor <;> push_cast <;> field_simp
  ring

/-- Explicit cutoff in the exponent, with no auxiliary scale parameter. -/
theorem cutoff {x : ℝ} (hx : 1/2 < x) (J : ℕ) :
    1/2 + 51/(2*(J:ℝ)+100) < x ↔ (51/(x-1/2)-100)/2 < (J:ℝ) := by
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity), div_lt_iff₀ (by norm_num),
    sub_lt_iff_lt_add, div_lt_iff₀ (sub_pos.mpr hx)]
  constructor <;> intro h <;> linarith only [h]

private theorem surplus {A B δ : ℝ} (hAB : A < B) (he : -1/2 + 5*δ ≤ A) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      2 * exp (A*T) + exp ((-1/2 + 5*δ)*T) ≤ exp (B*T) := by
  have hl : Tendsto (fun T : ℝ => exp ((B-A)*T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hAB))
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop 3)] with T ht hx
  refine ⟨ht,?_⟩
  have h := mul_le_mul_of_nonneg_right hx (exp_pos (A*T)).le
  rw [← exp_add,show (B-A)*T + A*T = B*T by ring] at h
  linarith only [h,exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht.le)]

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d J : ℕ} {ρ : ℂ}

/-- No smallness test on the scale parameter 50/(2J+100) is needed. -/
theorem geometric
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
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
  have he : -1/2 + 5*δ ≤ cost := by
    have h : 5*(1/D) ≤ 51/D := by field_simp; norm_num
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
  specialize hexp δ hδ hδ₁ ρ hδρ hρ₁ hpole
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, hApos, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  -- Apply dominance lemma. No sign choice outside this lemma.
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := OrbitPositive.positive_windows hc hδ hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, hconj _ _ (hS _ hz).1, hAc _ hz])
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
  -- Pack the good windows into regular bands.
  obtain ⟨k, hk, hpack⟩ := OrbitPacking.pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 2, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp,
    (scale_limit J).eventually (surplus hB he)] with b hb hm₁ hd hexp hmargin
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hT,hgain⟩ := hmargin
  change 0 < T at hT
  change 2 * exp (cost*T) + exp ((-1/2 + 5*δ)*T) ≤ exp (B*T) at hgain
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
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  -- The dominant signal more than absorbs the error.
  intro s hs
  obtain ⟨⟨hs₀, _⟩, hslog, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound g (log s) (log b / 2)
    (by rw [abs_of_nonneg hs₀]; exact hslog)
    (by change δ*T/10000 ≤ log b / 2; linarith only [hδT,hlog]))
  have hratio : exp (cost*T) = (b:ℝ)/m := by
    rw [← show log b - log m = cost*T from hcostT, ← log_div hb₀.ne' hm₀.ne',
      exp_log (div_pos hb₀ hm₀)]
  rw [hratio] at hgain
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hgain.trans hsum))

theorem at_exponent
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hJ : 0 < J) (_hδ : delta J < 1/1000) (hρ₀ : 1/2 + 10*delta J < ρ.re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g) := by
  apply geometric hexp hmain hconj hreal hJ _ hρ₁ hpole
  have hh : 51/(2*(J:ℝ)+100) ≤ 10*delta J := by unfold delta; field_simp; norm_num
  linarith only [hh,hρ₀]

/-- Weighted excess assuming a nonnegative real part for the sum of real-axis residues. -/
theorem selects :
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g) := by
  intro G _ w r d hexp hmain hconj hreal hpole
  obtain ⟨g₀, ρ, hρ₀, hρ₁, hρ⟩ := hpole
  -- For all sufficiently large J we can use ρ as the witness.
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  have hρδ : 1/2 + 10*delta J < ρ.re := by linarith only [hδ₂]
  exact at_exponent hexp hmain hconj hreal hJ hδ₁ hρδ hρ₁ ⟨g₀,hρ⟩ q hq

theorem multiples
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hpole : ∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0)
    (hJ : 0 < J) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ (n*J)
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g) := by
  have h : Tendsto (fun n : ℕ => n*J) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hJ) tendsto_id
  exact h.eventually (selects hexp hmain hconj hreal hpole)

end
end FieldTarget.OrbitSpread

#print axioms FieldTarget.OrbitSpread.delta_pos
#print axioms FieldTarget.OrbitSpread.delta_limit
#print axioms FieldTarget.OrbitSpread.scale_limit
#print axioms FieldTarget.OrbitSpread.geometry
#print axioms FieldTarget.OrbitSpread.cutoff
#print axioms FieldTarget.OrbitSpread.geometric
#print axioms FieldTarget.OrbitSpread.at_exponent
#print axioms FieldTarget.OrbitSpread.selects
#print axioms FieldTarget.OrbitSpread.multiples
