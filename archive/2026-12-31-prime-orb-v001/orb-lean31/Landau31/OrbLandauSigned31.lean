import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The real boundary of convergence of a nonnegative Laplace transform

This is the Taylor argument used in §§26 and 54. We use the
moment formula from Mathlib with X ≤ 0 almost everywhere. For the
Laplace transform of the negative part take X(t) = -t and incorporate
the nonnegative density in the measure. No probability hypothesis
or finite-mass hypothesis is needed.
-/

noncomputable section
namespace PrimeOrb.Landau
open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology Nat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {F : ℂ → ℂ} {x y a R : ℝ}

def term (X : Ω → ℝ) (x y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n ! : ℝ)⁻¹ * (y-x)^n) * (X ω ^ n * Real.exp (x * X ω))

theorem term_int (hx : x ∈ interior (integrableExpSet X μ)) (y : ℝ) (n : ℕ) :
    Integrable (term X x y n) μ :=
  (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hx n).const_mul _

theorem term_nonneg (hX : ∀ᵐ ω ∂μ, X ω ≤ 0) (hy : y ≤ x) (n : ℕ) :
    0 ≤ᵐ[μ] term X x y n := by
  filter_upwards [hX] with ω hω
  have nn := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) hω
  change 0 ≤ term X x y n ω
  rw [term,mul_assoc,← mul_assoc ((y-x)^n),← mul_pow]
  positivity

omit [MeasurableSpace Ω] in
theorem exponential_sum (X : Ω → ℝ) (x y : ℝ) (ω : Ω) :
    HasSum (fun n => term X x y n ω) (Real.exp (y * X ω)) := by
  have e := (NormedSpace.expSeries_div_hasSum_exp ((y-x) * X ω)).mul_right
    (Real.exp (x*X ω))
  rw [← Real.exp_eq_exp_ℝ,←Real.exp_add,show (y-x)*X ω+x*X ω = y*X ω by ring] at e
  convert e using 1
  ext n
  rw [term,mul_pow]
  ring

theorem integral_term (hx : x ∈ interior (integrableExpSet X μ))
    (he : F =ᶠ[𝓝 (x:ℂ)] complexMGF X μ) (y : ℝ) (n : ℕ) :
    (↑(∫ ω, term X x y n ω ∂μ) : ℂ) =
      (n ! : ℂ)⁻¹ • ((y:ℂ) - x)^n • iteratedDeriv n F (x:ℂ) := by
  have h : (x:ℂ).re ∈ interior (integrableExpSet X μ) := hx
  rw [he.iteratedDeriv_eq n, iteratedDeriv_complexMGF h]
  unfold term
  rw [integral_const_mul,Complex.ofReal_mul,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_exp,smul_eq_mul,mul_assoc]

/-- The Taylor series in one direction has nonnegative terms. Thus
convergence of the numerical series gives convergence of the integral. -/
theorem extend (hX : ∀ᵐ ω ∂μ, X ω ≤ 0)
    (hx : x ∈ interior (integrableExpSet X μ)) (hy : y ≤ x)
    (he : F =ᶠ[𝓝 (x:ℂ)] complexMGF X μ)
    (hd : DifferentiableOn ℂ F (ball (x:ℂ) R)) (hr : (y:ℂ) ∈ ball (x:ℂ) R) :
    y ∈ integrableExpSet X μ := by
  by_cases h0 : μ = 0
  · subst μ
    simp [integrableExpSet]
  have h : Summable (fun n => ∫ ω, term X x y n ω ∂μ) := by
    apply Complex.summable_ofReal.mp
    simp_rw [integral_term hx he]
    exact (Complex.hasSum_taylorSeries_on_ball hd hr).summable
  have hn (n : ℕ) : 0 ≤ ∫ ω, term X x y n ω ∂μ :=
    integral_nonneg_of_ae (term_nonneg hX hy n)
  have hs : Summable (fun n => ∫ ω, ‖term X x y n ω‖ ∂μ) := by
    refine h.congr fun n => integral_congr_ae ?_
    filter_upwards [term_nonneg hX hy n] with ω hω using (Real.norm_of_nonneg hω).symm
  have e := hasSum_integral_of_summable_integral_norm (fun n => term_int hx y n) hs
  have hz : 0 < ∫ ω, term X x y 0 ω ∂μ := by
    simpa [term,mgf] using mgf_pos' h0 (integrable_of_mem_integrableExpSet (interior_subset hx))
  have p : 0 < ∫ ω, (∑' n, term X x y n ω) ∂μ := by
    rw [← e.tsum_eq]
    exact h.tsum_pos hn 0 hz
  have eq : (fun ω => ∑' n, term X x y n ω) = (fun ω => Real.exp (y * X ω)) :=
    funext fun ω => (exponential_sum X x y ω).tsum_eq
  rw [eq] at p
  exact Integrable.of_integral_ne_zero p.ne'

/-- Regularity at the boundary moves the half-plane of convergence
strictly to the left. The equality is local on the right. -/
theorem across (hX : ∀ᵐ ω ∂μ, X ω ≤ 0)
    (hc : ∀ t, a < t → t ∈ integrableExpSet X μ)
    (ha : AnalyticAt ℂ F (a:ℂ))
    (he : ∀ᶠ z in 𝓝 (a:ℂ), a < z.re → F z = complexMGF X μ z) :
    ∃ b : ℝ, b < a ∧ b ∈ integrableExpSet X μ := by
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and he)
  let r := R/4
  let x := a+r
  let y := a-r
  have p : 0 < r := by unfold r; positivity
  have xs : a < x := by unfold x; linarith
  have ys : y < a := by unfold y; linarith
  have dx : dist (x:ℂ) (a:ℂ) = r := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr xs)]
    unfold x
    ring
  have dy : dist (y:ℂ) (x:ℂ) = 2*r := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr (ys.trans xs))]
    unfold x y
    ring
  have step {z : ℂ} (hz : z ∈ ball (x:ℂ) (5*r/2)) : dist z (a:ℂ) < R := by
    rw [mem_ball] at hz
    have e := dist_triangle z (x:ℂ) (a:ℂ)
    linarith only [hz,e,dx,show R = 4*r by unfold r;ring,p]
  have i : x ∈ interior (integrableExpSet X μ) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ioi_mem_nhds xs) (fun ⦃t⦄ ht => hc t ht))
  have eq : F =ᶠ[𝓝 (x:ℂ)] complexMGF X μ := by
    filter_upwards [ball_mem_nhds (x:ℂ) (show 0 < 5*r/2 by positivity),
      Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds
        (show a < (x:ℂ).re from xs))] with z hz hza
    exact (h (step hz)).2 hza
  exact ⟨y,ys,extend hX i (ys.trans xs).le eq
    (fun _ hz => (h (step hz)).1.differentiableAt.differentiableWithinAt)
    (show (y:ℂ) ∈ ball (x:ℂ) (5*r/2) by rw [mem_ball,dy];linarith)⟩

end PrimeOrb.Landau
end
#print axioms PrimeOrb.Landau.term_int
#print axioms PrimeOrb.Landau.term_nonneg
#print axioms PrimeOrb.Landau.exponential_sum
#print axioms PrimeOrb.Landau.integral_term
#print axioms PrimeOrb.Landau.extend
#print axioms PrimeOrb.Landau.across

noncomputable section
namespace PrimeOrb.Landau
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {F : ℂ → ℂ} {a b c : ℝ}

def Right (X : Ω → ℝ) (μ : Measure Ω) (a : ℝ) :=
  ∀ x : ℝ, a < x → x ∈ integrableExpSet X μ

lemma Right.inside (hc : Right X μ a) {x : ℝ} (hx : a < x) :
    x ∈ interior (integrableExpSet X μ) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ioi_mem_nhds hx) (fun ⦃t⦄ ht => hc t ht))

lemma Right.below (hc : Right X μ a)
    {y : ℝ} (hy : y ∈ integrableExpSet X μ) : Right X μ y := by
  intro x hx
  rcases lt_or_ge a x with e|e
  · exact hc x e
  exact convex_integrableExpSet.ordConnected.out hy (hc _ (lt_add_one a))
    ⟨hx.le,e.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem Right.germ (hc : Right X μ a)
    (hm : MeromorphicOn F {z | a < z.re})
    (he : ∃ w : ℂ, a < w.re ∧ F =ᶠ[𝓝 w] complexMGF X μ)
    {z : ℂ} (hz : a < z.re) : F =ᶠ[𝓝[≠] z] complexMGF X μ := by
  obtain ⟨w,hw,h⟩ := he
  have hg : MeromorphicOn (F - complexMGF X μ) {z | a < z.re} :=
    hm.sub fun _ hy => (analyticAt_complexMGF (hc.inside hy)).meromorphicAt
  have eq : meromorphicOrderAt (F - complexMGF X μ) w = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.mpr ?_
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    exact sub_eq_zero.mpr ht
  have z0 := hg.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_halfSpace_re_gt a).isPreconnected hw hz eq
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp z0] with t ht
  exact sub_eq_zero.mp ht

theorem Right.value (hc : Right X μ a)
    (hm : MeromorphicOn F {z | a < z.re})
    (he : ∃ w : ℂ, a < w.re ∧ F =ᶠ[𝓝 w] complexMGF X μ)
    {z : ℂ} (hz : a < z.re) (hf : AnalyticAt ℂ F z) :
    F z = complexMGF X μ z :=
  ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (analyticAt_complexMGF (hc.inside hz)).continuousAt).mp (hc.germ hm he hz)).eq_of_nhds

theorem right_real (hc : Right X μ a) (hm : MeromorphicOn F {z | b < z.re})
    (ha : b < a)
    (he : ∃ w : ℂ, a < w.re ∧ F =ᶠ[𝓝 w] complexMGF X μ) :
    ∀ᶠ x : ℝ in 𝓝[>] a, 0 ≤ (F x).re := by
  have hF : MeromorphicAt F (a:ℂ) := hm _ ha
  have h : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] a) (𝓝[≠] (a:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun heq => (show a < x from hx).ne' (Complex.ofReal_injective heq)
  have hh : MeromorphicOn F {z | a < z.re} := fun z hz => hm z (ha.trans hz)
  filter_upwards [self_mem_nhdsWithin,h.eventually hF.eventually_analyticAt] with x hx hf
  rw [hc.value hh he (show a < (x:ℂ).re from hx) hf,re_complexMGF_ofReal]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

/-- At a regular boundary we may modify the value at the center before
expanding in a Taylor series about a point to its right. -/
theorem lower_boundary (hX : ∀ᵐ ω ∂μ, X ω ≤ 0)
    (hc : Right X μ a) (hm : MeromorphicOn F {z | b < z.re})
    (ha : b < a)
    (he : ∃ w : ℂ, a < w.re ∧ F =ᶠ[𝓝 w] complexMGF X μ)
    (ho : 0 ≤ meromorphicOrderAt F (a:ℂ)) :
    ∃ d : ℝ, d < a ∧ Right X μ d := by
  obtain ⟨g,hg,eq⟩ := ((hm (a:ℂ) ha).meromorphicOrderAt_nonneg_iff).mp ho
  have heq : ∀ᶠ z in 𝓝 (a:ℂ), a < z.re → g z = complexMGF X μ z := by
    have hf : MeromorphicAt F (a:ℂ) := hm _ ha
    have hh : MeromorphicOn F {z | a < z.re} := fun z hz => hm z (ha.trans hz)
    have ho' := eventually_nhdsWithin_iff.mp (eq.and hf.eventually_analyticAt)
    filter_upwards [ho'] with z hz
    intro h
    have ne : z ≠ (a:ℂ) := by rintro rfl; simp at h
    obtain ⟨e,k⟩ := hz ne
    exact e.symm.trans (hc.value hh he h k)
  obtain ⟨d,hd,hc'⟩ := across hX hc hg heq
  exact ⟨d,hd,hc.below hc'⟩

/-- Landau's argument for the negative part. A real pole on the right
of b would give negative values on its right. The sign excludes such a
pole and continuation then excludes every nonreal pole as well. -/
theorem landau (hX : ∀ᵐ ω ∂μ, X ω ≤ 0)
    (hc : Right X μ c) (hb : b < c)
    (hm : MeromorphicOn F {z | b < z.re})
    (he : ∃ w : ℂ, c < w.re ∧ F =ᶠ[𝓝 w] complexMGF X μ)
    (hs : ∀ a : ℝ, b < a → meromorphicOrderAt F (a:ℂ) < 0 →
      ∀ᶠ x : ℝ in 𝓝[>] a, (F x).re < 0) :
    Right X μ b ∧ ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt F z := by
  let S := {x : ℝ | b ≤ x ∧ Right X μ x}
  have ne : S.Nonempty := ⟨c,hb.le,hc⟩
  have lo : b ∈ lowerBounds S := fun _ hx => hx.1
  have bd : BddBelow S := ⟨b,lo⟩
  let a := sInf S
  have ba : b ≤ a := le_csInf ne lo
  have ac : a ≤ c := csInf_le bd (show c ∈ S from ⟨hb.le,hc⟩)
  have h : Right X μ a := by
    intro x hx
    obtain ⟨y,hy,e⟩ := exists_lt_of_csInf_lt ne hx
    exact hy.2 _ e
  obtain ⟨w,hw,hwe⟩ := he
  have he' : ∃ w : ℂ, a < w.re ∧ F =ᶠ[𝓝 w] complexMGF X μ :=
    ⟨w,ac.trans_lt hw,hwe⟩
  have ab : a = b := by
    by_contra e
    have hba := lt_of_le_of_ne ba (Ne.symm e)
    have order : 0 ≤ meromorphicOrderAt F (a:ℂ) := by
      by_contra! fail
      obtain ⟨x,hx,hx'⟩ := ((right_real h hm hba he').and (hs a hba fail)).exists
      exact hx.not_gt hx'
    obtain ⟨d,hd,k⟩ := lower_boundary hX h hm hba he' order
    have mem : max b d ∈ S := ⟨le_max_left ..,fun x hx =>
      k x (lt_of_le_of_lt (le_max_right ..) hx)⟩
    exact (max_lt hba hd).not_ge (csInf_le bd mem)
  rw [ab] at h he'
  refine ⟨h,fun z hz => ?_⟩
  rw [meromorphicOrderAt_congr (h.germ hm he' hz)]
  exact (analyticAt_complexMGF (h.inside hz)).meromorphicOrderAt_nonneg

end PrimeOrb.Landau
end
#print axioms PrimeOrb.Landau.Right.germ
#print axioms PrimeOrb.Landau.Right.value
#print axioms PrimeOrb.Landau.right_real
#print axioms PrimeOrb.Landau.lower_boundary
#print axioms PrimeOrb.Landau.landau

noncomputable section
namespace PrimeOrb.Landau
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
  {A G : ℂ → ℂ} {b c : ℝ}

lemma subtract_regular {z : ℂ} (ha : AnalyticAt ℂ A z) (hm : MeromorphicAt G z)
    (ho : 0 ≤ meromorphicOrderAt G z) :
    0 ≤ meromorphicOrderAt (A-G) z := by
  obtain ⟨g,hg,eq⟩ := hm.meromorphicOrderAt_nonneg_iff.mp ho
  exact (ha.meromorphicAt.sub hm).meromorphicOrderAt_nonneg_iff.mpr
    ⟨A-g,ha.sub hg,Filter.EventuallyEq.rfl.sub eq⟩

/-- A positive real residue makes the complementary transform negative
immediately to the right of the real pole. -/
theorem residue_sign {a r : ℝ} (hp : 0 < r) (ha : AnalyticAt ℂ A (a:ℂ))
    (hr : Tendsto (fun x : ℝ => (x-a)*(G x).re) (𝓝[>] a) (𝓝 r)) :
    ∀ᶠ x : ℝ in 𝓝[>] a, ((A-G) x).re < 0 := by
  have ht : Tendsto (fun x : ℝ => (A x).re) (𝓝[>] a) (𝓝 (A a).re) :=
    (Complex.continuous_re.continuousAt.comp (ha.continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have ht' : Tendsto (fun x : ℝ => (x-a)*(A x).re) (𝓝[>] a) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds).sub_const a).mul ht
  filter_upwards [self_mem_nhdsWithin,ht'.eventually_lt hr hp] with x hx hlt
  rw [Pi.sub_apply,Complex.sub_re]
  exact sub_neg.mpr (lt_of_mul_lt_mul_left hlt (sub_nonneg.mpr (show a < x from hx).le))

/-- The one-sided Landau conclusion for a signed transform. The analytic
function A may be the absolutely convergent positive part. -/
theorem signed (hX : ∀ᵐ ω ∂μ, X ω ≤ 0)
    (hc : Right X μ c) (hb : b < c)
    (ha : AnalyticOnNhd ℂ A {z | b < z.re})
    (hm : MeromorphicOn G {z | b < z.re})
    (he : ∃ w : ℂ, c < w.re ∧ G =ᶠ[𝓝 w] (A - complexMGF X μ))
    (hs : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun x : ℝ => (x-a)*(G x).re) (𝓝[>] a) (𝓝 r)) :
    Right X μ b ∧ ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z := by
  obtain ⟨w,hw,k⟩ := he
  have hg : MeromorphicOn (A-G) {z | b < z.re} := ha.meromorphicOn.sub hm
  have eq : (A-G) =ᶠ[𝓝 w] complexMGF X μ := by
    filter_upwards [k] with u hu
    rw [Pi.sub_apply,hu,Pi.sub_apply,sub_sub_cancel]
  have sign (a : ℝ) (h : b < a) (p : meromorphicOrderAt (A-G) (a:ℂ) < 0) :
      ∀ᶠ x : ℝ in 𝓝[>] a, ((A-G) x).re < 0 := by
    have bad : meromorphicOrderAt G (a:ℂ) < 0 := by
      by_contra! ho
      exact p.not_ge (subtract_regular (ha (a:ℂ) h) (hm _ h) ho)
    obtain ⟨r,hp,hr⟩ := hs a h bad
    exact residue_sign hp (ha _ h) hr
  obtain ⟨ok,h⟩ := landau hX hc hb hg ⟨w,hw,eq⟩ sign
  refine ⟨ok, fun z hz => ?_⟩
  simpa only [sub_sub_cancel] using subtract_regular (ha z hz) (hg z hz) (h z hz)

end PrimeOrb.Landau
end
#print axioms PrimeOrb.Landau.residue_sign
#print axioms PrimeOrb.Landau.signed

noncomputable section
namespace PrimeOrb.Landau
open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Topology ENNReal
set_option maxHeartbeats 1200000

def half : Measure ℝ := volume.restrict (Ici 0)
def delay (t : ℝ) := -t
def part (V : ℝ → ℝ) : Measure ℝ :=
  half.withDensity (fun t => ENNReal.ofReal (max (V t) 0))

def laplace (V : ℝ → ℝ) (z : ℂ) :=
  ∫ t in Ici (0:ℝ), (V t : ℂ) * Complex.exp (-(z * t))

variable {V : ℝ → ℝ} {G : ℂ → ℂ} {b c d : ℝ}

lemma delay_nonpos (V : ℝ → ℝ) : ∀ᵐ t ∂part V, delay t ≤ 0 := by
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous half _).ae_le ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:ℝ)))] with t ht
  exact neg_nonpos.mpr ht

lemma density_meas (hm : AEMeasurable V half) :
    AEMeasurable (fun t => ENNReal.ofReal (max (V t) 0)) half :=
  (hm.sup aemeasurable_const).ennreal_ofReal

lemma converges_part (hm : AEMeasurable V half) {t : ℝ}
    (hi : IntegrableOn (fun u : ℝ => Real.exp (-t*u)*max (V u) 0) (Ici 0)) :
    t ∈ integrableExpSet delay (part V) := by
  apply (integrable_withDensity_iff_integrable_smul₀' (density_meas hm)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  change Integrable (fun u => Real.exp (-t*u)*max (V u) 0) half at hi
  simpa only [smul_eq_mul,ENNReal.toReal_ofReal (le_max_right _ (0:ℝ)),
    delay,mul_neg,neg_mul,mul_comm] using hi

lemma negative_part (hv : LocallyIntegrableOn V (Ici 0))
    (hg : V =O[atTop] fun u => Real.exp (d*u)) :
    Right delay (part (-V)) d := by
  intro t ht
  have hm : AEMeasurable V half := hv.aestronglyMeasurable.aemeasurable
  apply converges_part hm.neg
  have hi := integrableOn_exp_neg_mul_of_isBigO_exp hv hg ht
  have h1 : Measurable fun u : ℝ => Real.exp (-t*u) := by fun_prop
  exact hi.norm.mono' ((h1.aemeasurable.mul (hm.neg.sup aemeasurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs,Pi.neg_apply,abs_mul,abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (le_max_right _ 0)]
      exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le)

def kernelPart (V : ℝ → ℝ) (z : ℂ) (t : ℝ) :=
  max (V t) 0 • Complex.exp (z * (delay t : ℂ))

theorem part_formula (hm : AEMeasurable V half) {z : ℂ}
    (hz : z.re ∈ interior (integrableExpSet delay (part V))) :
    Integrable (kernelPart V z) half ∧
      complexMGF delay (part V) z = ∫ t, kernelPart V z t ∂half := by
  have h := density_meas hm
  have ht : ∀ᵐ t ∂half, ENNReal.ofReal (max (V t) 0) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq (t : ℝ) : (ENNReal.ofReal (max (V t) 0)).toReal = max (V t) 0 :=
    ENNReal.toReal_ofReal (le_max_right ..)
  constructor
  · have hi := (integrable_withDensity_iff_integrable_smul₀' h ht).mp
      (integrable_cexp_mul_of_re_mem_interior_integrableExpSet (z := z) hz)
    unfold kernelPart
    simpa only [eq] using hi
  · unfold complexMGF part
    rw [integral_withDensity_eq_integral_toReal_smul₀ h ht]
    simp only [eq,kernelPart]

theorem split_transform (hm : AEMeasurable V half) {z : ℂ}
    (hp : z.re ∈ interior (integrableExpSet delay (part V)))
    (hn : z.re ∈ interior (integrableExpSet delay (part (-V)))) :
    laplace V z = (complexMGF delay (part V) - complexMGF delay (part (-V))) z := by
  obtain ⟨ip,ep⟩ := part_formula (z := z) hm hp
  obtain ⟨ineg,en⟩ := part_formula (V := -V) (z := z) hm.neg hn
  rw [Pi.sub_apply,ep,en,← integral_sub ip ineg]
  unfold laplace
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have m : max (V t) 0 - max (-V t) 0 = V t := by
    rcases le_total (V t) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  simp only [kernelPart,delay,Pi.neg_apply,Complex.ofReal_neg,mul_neg]
  rw [← sub_smul,m,Complex.real_smul]

/-- A limit at a simple real pole gives precisely the real-axis condition
used in the one-sided theorem. -/
lemma real_residue {a r : ℝ}
    (hr : Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ))) :
    Tendsto (fun x : ℝ => (x-a)*(G x).re) (𝓝[>] a) (𝓝 r) := by
  have h : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] a) (𝓝[≠] (a:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => (show a < x from hx).ne' (Complex.ofReal_injective e)
  simpa [Function.comp_def,Complex.mul_re] using Complex.continuous_re.continuousAt.tendsto.comp
    (hr.comp h)

/-- Lemma 54.1. The conclusion is stated as holomorphy of the continuation
after assigning the values at removable singularities. -/
theorem positive_part (hv : LocallyIntegrableOn V (Ici 0))
    (hg : V =O[atTop] fun u => Real.exp (d*u))
    (hm : MeromorphicOn G {z | b < z.re})
    (he : ∀ z : ℂ, c < z.re → G z = laplace V z)
    (hs : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ)))
    (hp : ∀ t : ℝ, b < t →
      IntegrableOn (fun u : ℝ => Real.exp (-t*u)*max (V u) 0) (Ici 0)) :
    (∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z) ∧
      AnalyticOnNhd ℂ (laplace V) {z | b < z.re} ∧
      (∀ z : ℂ, b < z.re → G =ᶠ[𝓝[≠] z] laplace V) := by
  have hV : AEMeasurable V half := hv.aestronglyMeasurable.aemeasurable
  have pos : Right delay (part V) b := fun t ht => converges_part hV (hp t ht)
  have neg := negative_part hv hg
  let m := max b (max c d) + 1
  have bm : b < m := by unfold m; linarith [le_max_left b (max c d)]
  have cm : c < m := by unfold m; linarith [(le_max_left c d).trans (le_max_right b (max c d))]
  have dm : d < m := by unfold m; linarith [(le_max_right c d).trans (le_max_right b (max c d))]
  have eq : ∃ w : ℂ, m < w.re ∧ G =ᶠ[𝓝 w]
      (complexMGF delay (part V) - complexMGF delay (part (-V))) := by
    let w : ℂ := (m+1:ℝ)
    have hw : m < w.re := by simp [w]
    refine ⟨w,hw,?_⟩
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (eventually_gt_nhds hw)] with z hz
    exact (he _ (cm.trans hz)).trans (split_transform hV
      (pos.inside (bm.trans hz)) (neg.inside (dm.trans hz)))
  have an : AnalyticOnNhd ℂ (complexMGF delay (part V)) {z | b < z.re} :=
    fun _ h => analyticAt_complexMGF (pos.inside h)
  obtain ⟨neg',h⟩ := signed (delay_nonpos (-V)) (c := m)
    (fun x hx => neg x (dm.trans hx)) bm an hm eq (by
      intro a ha ho
      obtain ⟨r,hr,e⟩ := hs a ha ho
      exact ⟨r,hr,real_residue e⟩)
  have h₁ : AnalyticOnNhd ℂ (complexMGF delay (part (-V))) {z | b < z.re} :=
    fun _ t => analyticAt_complexMGF (neg'.inside t)
  have ready (z : ℂ) (hz : b < z.re) :
      laplace V =ᶠ[𝓝 z] (complexMGF delay (part V) - complexMGF delay (part (-V))) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (eventually_gt_nhds hz)] with u hu
    exact split_transform hV (pos.inside hu) (neg'.inside hu)
  have ok : AnalyticOnNhd ℂ (laplace V) {z | b < z.re} := fun z hz =>
    ((an z hz).sub (h₁ z hz)).congr (ready z hz).symm
  refine ⟨h,ok,fun z hz => ?_⟩
  obtain ⟨w,hw,t⟩ := eq
  have hgerm := t.trans (ready w (bm.trans hw)).symm
  have zero : meromorphicOrderAt (G - laplace V) w = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.mpr ?_
    filter_upwards [hgerm.filter_mono nhdsWithin_le_nhds] with v hv'
    exact sub_eq_zero.mpr hv'
  have z0 := (hm.sub ok.meromorphicOn).meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_halfSpace_re_gt b).isPreconnected (bm.trans hw) hz zero
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp z0] with t ht
  exact sub_eq_zero.mp ht

end PrimeOrb.Landau
end
#print axioms PrimeOrb.Landau.positive_part
