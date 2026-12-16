import AxisMean
import LiuPhase

/-!
A finite Gaussian test on a mesh of shifts. The implication in each direction
uses only a scalar prime series and its residues. The calculation uses the
project's leading phase argument and the Gaussian contour API of OpenAI math,
Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.LiuGaussian
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology OrbitGauss
open LiuDottie (widths)
open private finite_window from OrbitGaussRead
open private exists_goodBox from OrbitGaussBox

def rate (δ : ℝ) := δ^2 / 10^12

/-- Each sum is finite. Only i/T in the prescribed interval is tested. -/
def Mesh (w : Nat.Primes → ℝ) (d : ℕ) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, (∀ p, p ∈ P ↔ |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000) ∧
    (∑ p ∈ P, w p * density (rate δ*T) (log p.val - (T - (i:ℝ)/T))) ≤
      1/(d:ℝ) + C * err δ T

variable {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}

private theorem main_term (ha : PrimeAnalytic w r d) : (r 1).re = 1/(d:ℝ) := by
  have he : r 1 = 1 / (d : ℂ) := by simpa using ha.boundary 1 (by simp)
  rw [he,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]

private theorem near {u T δ : ℝ} (hu : 0 ≤ u) (hv : u ≤ δ*T) :
    |T-u-T| ≤ 2*δ*T := by rw [abs_le]; constructor <;> linarith

/-- With no other residues, the upper bound holds on every sufficiently late grid. -/
theorem of_vanish (ha : PrimeAnalytic w r d)
    (hz : ∀ z : ℂ, 1/2 < z.re → z.re < 1 → r z = 0) : Mesh w d := by
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (1/1000) :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))
  apply hh.frequently.mono
  intro δ hd
  have hδ := hd.1
  have hc : 0 < rate δ := by unfold rate; positivity
  let H := Real.sqrt (32 / rate δ)
  have hp : 0 < H := by unfold H; positivity
  have hH : 32 ≤ rate δ * H^2 := by
    rw [← div_le_iff₀' hc,show H^2 = 32/rate δ from Real.sq_sqrt (by positivity)]
  obtain ⟨F,hw,box⟩ := exists_goodBox (S := ∅) ha hd.2
    (a := 1/2 + δ/2) ⟨by linarith,by linarith⟩ hp hH
    (by simp) (fun z ha' hb _ hn => False.elim (hn (hz z (by linarith) hb)))
  obtain ⟨C,upper⟩ := box.shift hw
  refine ⟨C,?_⟩
  apply ((tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2)).frequently.mono
  intro T hT i hi
  change 2 ≤ rate δ*T at hT
  have ht : 0 < T := pos_of_mul_pos_right (by linarith : 0 < rate δ*T) hc.le
  let u := (i:ℝ)/T
  have win : Window δ (rate δ) T (T-u) :=
    ⟨hδ,hd.2,hc,le_rfl,hT,near (by positivity) hi⟩
  obtain ⟨P,hP⟩ := finite_window T u (δ*T/20000)
  refine ⟨P,hP,?_⟩
  have hv := upper T _ win
  rw [norm_sub_rev] at hv
  have he := (Complex.re_le_norm _).trans hv
  rw [Complex.sub_re] at he
  rw [Finset.sum_insert (by simp), Finset.sum_empty, add_zero,
    show (r 1 * kernel (rate δ*T) (T-u) 1).re = 1/(d:ℝ) by simp [kernel,main_term ha]] at he
  have hs := hw.hasSum_density win.var_pos (T-u)
  have hle := hs.summable.sum_le_tsum P
    (fun p _ => mul_nonneg (ha.nonneg p) (density_nonneg _ _))
  rw [hs.tsum_eq] at hle
  exact hle.trans (sub_le_iff_le_add'.mp he)

private theorem sample {T x ℓ : ℝ} (ht : 0 < T) (hx : 0 ≤ x) (hl : 1 ≤ ℓ*T) :
    ∃ i : ℕ, (i:ℝ)/T ∈ Icc x (x+ℓ) := by
  refine ⟨⌈x*T⌉₊,(le_div_iff₀ ht).mpr (Nat.le_ceil _),(div_le_iff₀ ht).mpr ?_⟩
  linarith [Nat.ceil_lt_add_one (mul_nonneg hx ht.le)]

private theorem beats {a B : ℝ} (ha : a < B) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, M * exp (a*T) < exp (B*T) := by
  have hl : Tendsto (fun T : ℝ => exp ((B-a)*T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr ha))
  filter_upwards [hl.eventually (eventually_gt_atTop M)] with T h
  have hh := mul_lt_mul_of_pos_right h (exp_pos (a*T))
  rw [← exp_add,show (B-a)*T + a*T = B*T by ring] at hh
  exact hh

/-- Every surviving residue forces a violation at a mesh point. -/
theorem vanish (ha : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re) (test : Mesh w d)
    (ρ : ℂ) (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : r ρ = 0 := by
  by_contra hit
  obtain ⟨B,hB,hρB⟩ := exists_between (show (-1:ℝ)/2 < ρ.re - 1 by linarith)
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), B < score (rate δ) ρ 0 := by
    have h : Continuous (fun δ => score (rate δ) ρ 0) := by unfold score rate; fun_prop
    have h0 : B < score (rate 0) ρ 0 := by simpa [rate,score] using hρB
    exact (h.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,⟨C,cap⟩,hscore,hδ,hsmall,hρ,he⟩ := (test.and_eventually
    (hs.and (show ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1/1000 ∧
        1/2+δ < ρ.re ∧ -1/2 + 3*δ < B by
      filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT
        (show 0 < min (1/1000) (min (ρ.re-1/2) ((B+1/2)/3)) by
          exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))))] with δ hx
      simp only [mem_Ioo,lt_min_iff] at hx
      exact ⟨hx.1,hx.2.1,by linarith [hx.2.2.1],by linarith [hx.2.2.2]⟩))).exists
  let c := rate δ
  have hc : 0 < c := by unfold c rate; positivity
  obtain ⟨S,hρS,hS,hnz,hbox⟩ := boxes (G := Unit) (w := fun _ => w) (r := fun _ => r)
    (fun _ => ha) hδ hsmall hc hρ hu ⟨(),hit⟩
  obtain ⟨z,hz,lo,hi,gap,hlo,hwidth,hhi,hgap,hdom⟩ :=
    OrbitLeader.leading_score hc hδ hρS hscore
  obtain ⟨hz₁,hz₂⟩ := hS z hz
  obtain ⟨_,hg⟩ := hnz z hz
  have harg (him : z.im = 0) : (r z).arg = 0 := by
    have hEq : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    exact Complex.arg_eq_zero_iff.mpr ⟨by simpa only [hEq] using sign z.re hz₁ hz₂,
      Complex.conj_eq_iff_im.mp (by rw [← ha.conj hz₁, Complex.conj_eq_iff_im.mpr him])⟩
  obtain ⟨a,H,F,hF,box⟩ := hbox ()
  obtain ⟨K,lower⟩ := box.lower hF
  obtain ⟨L,ℓ,hL,hℓ,arc⟩ := widths c z (κ := 1/2) (by norm_num)
  have hd := OrbitPhase.sum_lower_bound (c := c) (B := B) hz r hg (ha.conj hz₁) hgap
  obtain ⟨T,good,ht,htc,htw,htℓ,hgain,hsum⟩ := (cap.and_eventually
    ((eventually_gt_atTop (0:ℝ)).and
      (((tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2)).and
      (((tendsto_id.const_mul_atTop (sub_pos.mpr hwidth)).eventually (eventually_ge_atTop L)).and
      (((tendsto_id.const_mul_atTop hℓ).eventually (eventually_ge_atTop 1)).and
      ((beats he (C+K)).and hd)))))).exists
  change L ≤ (hi-lo)*T at htw
  obtain ⟨x,hx,hx',hw⟩ := arc (r z) harg T (lo*T)
  obtain ⟨i,hi'⟩ := sample ht ((mul_pos hlo ht).le.trans hx) htℓ
  let u := (i:ℝ)/T
  have hu₀ : lo*T ≤ u := hx.trans hi'.1
  have hu₁ : u ≤ hi*T := hi'.2.trans (hx'.trans (by linarith))
  have hp := (mul_pos hlo ht).le.trans hu₀
  have htop := hu₁.trans (mul_le_mul_of_nonneg_right hhi.le ht.le)
  have win : Window δ c T (T-u) := ⟨hδ,hsmall,hc,le_rfl,htc,near hp htop⟩
  obtain ⟨P,hP,hupper⟩ := good i htop
  have hr := lower T _ win P (fun p h => by
    have hh := le_of_not_ge (mt (hP p).mpr h)
    rw [show log p.val - (T-u) = log p.val - T + u by ring]
    exact hh)
  have hone : (1:ℂ) ∉ S := fun hy => by simpa using (hS 1 hy).2
  rw [Finset.sum_insert hone, show (r 1 * kernel (c*T) (T-u) 1).re = 1/(d:ℝ) by
    simp [kernel,main_term ha]] at hr
  obtain ⟨hl',hr'⟩ := hdom (u/T) ⟨(le_div_iff₀ ht).mpr hu₀,(div_le_iff₀ ht).mpr hu₁⟩
  have big := hsum u hl' hr' (hw _ hi')
  simp only [kernel,phase,Complex.ofReal_mul,Complex.ofReal_sub] at hr big
  change (C+K)*err δ T < exp (B*T) at hgain
  change (∑ p ∈ P, w p * density (c*T) (log p.val - (T-u))) ≤ 1/(d:ℝ) + C * err δ T at hupper
  linarith only [big,hr,hupper,hgain]

theorem criterion (ha : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re) :
    Mesh w d ↔ ∀ z : ℂ, 1/2 < z.re → z.re < 1 → r z = 0 :=
  ⟨vanish ha sign,of_vanish ha⟩

end FieldTarget.LiuGaussian

#print axioms FieldTarget.LiuGaussian.of_vanish
#print axioms FieldTarget.LiuGaussian.vanish
#print axioms FieldTarget.LiuGaussian.criterion
