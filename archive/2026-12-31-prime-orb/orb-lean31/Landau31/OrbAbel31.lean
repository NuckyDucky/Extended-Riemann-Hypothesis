import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity

/- The two parts of the Laplace integral -/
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
theorem positive_both (hv : LocallyIntegrableOn V (Ici 0))
    (hg : V =O[atTop] fun u => Real.exp (d*u))
    (hm : MeromorphicOn G {z | b < z.re})
    (he : ∀ z : ℂ, c < z.re → G z = laplace V z)
    (hs : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ)))
    (hp : ∀ t : ℝ, b < t →
      IntegrableOn (fun u : ℝ => Real.exp (-t*u)*max (V u) 0) (Ici 0)) :
    Right delay (part V) b ∧ Right delay (part (-V)) b ∧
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
  refine ⟨pos,neg',h,ok,fun z hz => ?_⟩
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
#print axioms PrimeOrb.Landau.positive_both

/- Principal parts and weights -/
/-!
# Logarithmic intervals and the residues of a prime series

The meromorphic function may have an arbitrary value at a removed
point. I use the order of its punctured germ. A coefficient of zero
means that there is no pole. The coefficients to which this test is
applied already combine the orders of all factors at the same point.
-/
noncomputable section
namespace PrimeOrb.BoxPole
open Filter Set
open scoped Topology

/-- The simple principal part of a meromorphic function, including
the case of a regular point. -/
structure Simple (F : ℂ → ℂ) (p r : ℂ) : Prop where
  mer : MeromorphicAt F p
  lim : Tendsto (fun z => (z-p)*F z) (𝓝[≠] p) (𝓝 r)

variable {F A : ℂ → ℂ} {p r : ℂ}

lemma Simple.analytic (h : AnalyticAt ℂ A p) : Simple A p 0 := by
  refine ⟨h.meromorphicAt, ?_⟩
  have t : Tendsto (fun z : ℂ => z) (𝓝[≠] p) (𝓝 p) := nhdsWithin_le_nhds
  simpa using (t.sub_const p).mul (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

lemma Simple.add (h : Simple F p r) (a : AnalyticAt ℂ A p) :
    Simple (fun z => F z + A z) p r := by
  refine ⟨h.mer.add a.meromorphicAt, ?_⟩
  simp only [mul_add]
  simpa only [add_zero] using h.lim.add (Simple.analytic a).lim

lemma Simple.mul (h : Simple F p r) (a : AnalyticAt ℂ A p) :
    Simple (fun z => A z * F z) p (A p * r) := by
  refine ⟨a.meromorphicAt.mul h.mer, ?_⟩
  refine ((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul h.lim).congr' ?_
  exact Eventually.of_forall fun z => mul_left_comm (A z) (z-p) (F z)

lemma Simple.of_regular_part (h : AnalyticAt ℂ (fun z => F z - r/(z-p)) p) :
    Simple F p r := by
  have principal : Simple (fun z => r/(z-p)) p r := by
    refine ⟨(MeromorphicAt.const r p).div (analyticAt_id.sub analyticAt_const).meromorphicAt, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (mul_div_cancel₀ r (sub_ne_zero.mpr (show z ≠ p from hz))).symm
  simpa only [add_sub_cancel] using principal.add h

theorem Simple.regular_iff (h : Simple F p r) :
    0 ≤ meromorphicOrderAt F p ↔ r = 0 := by
  have ma : MeromorphicAt (fun z => z-p) p :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have eq : r = 0 ↔ Tendsto ((fun z => z-p) * F) (𝓝[≠] p) (𝓝 0) :=
    ⟨fun e => e ▸ h.lim, fun t => tendsto_nhds_unique h.lim t⟩
  rw [eq, tendsto_zero_iff_meromorphicOrderAt_pos (ma.mul h.mer),
    meromorphicOrderAt_mul ma h.mer,meromorphicOrderAt_id_sub_const]
  cases meromorphicOrderAt F p with
  | top => simp
  | coe k =>
    change (((0:ℤ) : WithTop ℤ) ≤ ↑k ↔ ((0:ℤ) : WithTop ℤ) < ↑(1+k))
    rw [WithTop.coe_le_coe,WithTop.coe_lt_coe]
    omega

def H (a : ℝ) : ℂ → ℂ := dslope (fun z => Complex.exp (a*z)) 0

lemma H_analytic (a : ℝ) (p : ℂ) : AnalyticAt ℂ (H a) p :=
  (show AnalyticAt ℂ (fun z : ℂ => Complex.exp (a*z)) p by fun_prop).dslope 0

@[simp] lemma H_zero (a : ℝ) : H a 0 = a := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (a:ℂ)).cexp
  rw [H, dslope_same, h.deriv]

lemma H_eq (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    H a z = (Complex.exp (a*z)-1)/z := by
  simp [H, dslope_of_ne _ hz, slope_def_field]

theorem H_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < 0) : H a z ≠ 0 := by
  have h : z ≠ 0 := by rintro rfl; simp at hz
  rw [H_eq a h]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have small : ‖Complex.exp (a*z)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_pos_of_neg ha hz
  intro e
  simp [e] at small

theorem H_pos {a x : ℝ} (ha : 0 < a) (hx : x < 0) :
    ∃ t : ℝ, 0 < t ∧ H a x = (t:ℂ) := by
  refine ⟨(Real.exp (a*x)-1)/x, div_pos_of_neg_of_neg
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha hx))) hx, ?_⟩
  rw [H_eq a (Complex.ofReal_ne_zero.mpr hx.ne)]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_one]

end PrimeOrb.BoxPole
end
#print axioms PrimeOrb.BoxPole.Simple.of_regular_part
#print axioms PrimeOrb.BoxPole.Simple.regular_iff
#print axioms PrimeOrb.BoxPole.H_analytic
#print axioms PrimeOrb.BoxPole.H_zero
#print axioms PrimeOrb.BoxPole.H_ne
#print axioms PrimeOrb.BoxPole.H_pos

noncomputable section
namespace PrimeOrb.BoxPole
open Filter Set
open scoped Topology

/-- F is in the variable s, with unit residue at 1. Its coefficients may
already be sums of several signed orders. -/
structure Data (F R : ℂ → ℂ) : Prop where
  regular (s : ℂ) : 1/2 < s.re → AnalyticAt ℂ (fun u => F u - R s/(u-s)) s
  one : R 1 = 1
  right (s : ℂ) : 1 ≤ s.re → s ≠ 1 → R s = 0
  sign (x : ℝ) : 1/2 < x → x < 1 → ∃ t : ℝ, 0 ≤ t ∧ R x = (t:ℂ)

def centered (F : ℂ → ℂ) (z : ℂ) : ℂ := F (1+z) - 1/z
def coeff (R : ℂ → ℂ) (z : ℂ) := if z = 0 then 0 else R (1+z)

variable {F R K A : ℂ → ℂ} {z : ℂ}

lemma Data.center (h : Data F R) (hz : -(1/2) < z.re) :
    Simple (centered F) z (coeff R z) := by
  have an : AnalyticAt ℂ (fun v => F (1+v) - R (1+z)/(v-z)) z := by
    have g : AnalyticAt ℂ (fun v : ℂ => 1+v) z := by fun_prop
    have hh : 1/2 < (1+z).re := by simp; linarith
    simpa only [Function.comp_def, add_sub_add_left_eq_sub] using
      (h.regular _ hh).comp g
  unfold centered
  by_cases zero : z = 0
  · subst z
    rw [coeff,ite_eq_left rfl]
    apply Simple.analytic
    simpa only [add_zero,sub_zero,h.one] using an
  · have correction : AnalyticAt ℂ (fun u : ℂ => -(1/u)) z :=
      (analyticAt_const.div analyticAt_id zero).neg
    have base : Simple (fun u => F (1+u)) z (R (1+z)) := Simple.of_regular_part an
    simpa only [coeff,ite_eq_right zero,sub_eq_add_neg] using base.add correction

lemma Data.boundary (h : Data F R) (hz : 0 ≤ z.re) : coeff R z = 0 := by
  unfold coeff
  split
  · rfl
  next hn =>
    exact h.right (1+z) (by simpa using hz) (by simpa using hn)

/-- A multiplier may vanish on the imaginary axis. Its value at zero is
used only for cancelling the main term. -/
structure Multiplier (K : ℂ → ℂ) : Prop where
  analytic (z : ℂ) : AnalyticAt ℂ K z
  ne (z : ℂ) : z.re < 0 → K z ≠ 0
  pos (x : ℝ) : x < 0 → ∃ t : ℝ, 0 < t ∧ K x = (t:ℂ)

theorem interval {a : ℝ} (ha : 0 < a) : Multiplier (H a) :=
  ⟨H_analytic a, fun _ => H_ne ha, fun _ => H_pos ha⟩

theorem Multiplier.product {L : ℂ → ℂ} (l : Multiplier L) (k : Multiplier K) :
    Multiplier (fun z => L z*K z) := by
  refine ⟨fun z => (l.analytic z).mul (k.analytic z),
    fun z hz => mul_ne_zero (l.ne z hz) (k.ne z hz), ?_⟩
  intro x hx
  obtain ⟨u,hu,eu⟩ := l.pos x hx
  obtain ⟨v,hv,ev⟩ := k.pos x hx
  exact ⟨u*v, mul_pos hu hv, by rw [eu,ev,Complex.ofReal_mul]⟩

/-- Analytic representative of K(z) F(1+z) - K(0)/z + A(z). -/
def transform (F K A : ℂ → ℂ) (z : ℂ) : ℂ :=
  K z * centered F z + dslope K 0 z + A z

theorem transform_eq (F K A : ℂ → ℂ) (hz : z ≠ 0) :
    transform F K A z = K z * F (1+z) - K 0 / z + A z := by
  rw [transform,centered,dslope_of_ne _ hz,slope_def_field,sub_zero]
  ring

theorem Data.transform_simple (h : Data F R) (k : Multiplier K)
    (a : AnalyticOnNhd ℂ A univ) (hz : -(1/2) < z.re) :
    Simple (transform F K A) z (K z * coeff R z) :=
  ((((h.center hz).mul (k.analytic z)).add ((k.analytic z).dslope 0)).add (a z (mem_univ _)))

theorem Data.strip_iff (h : Data F R) (k : Multiplier K)
    (a : AnalyticOnNhd ℂ A univ) (hz : -(1/2) < z.re) (hn : z.re < 0) :
    0 ≤ meromorphicOrderAt (transform F K A) z ↔ R (1+z) = 0 := by
  have nz : z ≠ 0 := by rintro rfl; simp at hn
  rw [(h.transform_simple k a hz).regular_iff, mul_eq_zero,
    or_iff_right (k.ne z hn),coeff,ite_eq_right nz]

theorem Data.real_pole (h : Data F R) (k : Multiplier K)
    (a : AnalyticOnNhd ℂ A univ) (x : ℝ) (hx : -(1/2) < x)
    (hp : meromorphicOrderAt (transform F K A) (x:ℂ) < 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto
      (fun z : ℂ => (z-x)*transform F K A z) (𝓝[≠] (x:ℂ)) (𝓝 (r:ℂ)) := by
  have S := h.transform_simple k a (z := (x:ℂ)) hx
  have nonzero : K x * coeff R x ≠ 0 := mt S.regular_iff.mpr hp.not_ge
  have neg : x < 0 := by
    by_contra! ha
    exact nonzero (by rw [h.boundary (z := (x:ℂ)) ha,mul_zero])
  obtain ⟨u,hu,eu⟩ := k.pos x neg
  obtain ⟨v,hv,ev⟩ := h.sign (1+x) (by linarith) (by linarith)
  have eq : K x * coeff R x = ((u*v:ℝ):ℂ) := by
    rw [eu,coeff,ite_eq_right (Complex.ofReal_ne_zero.mpr neg.ne),Complex.ofReal_mul,
      ← ev,Complex.ofReal_add,Complex.ofReal_one]
  have hp' : 0 < u*v := (mul_nonneg hu.le hv).lt_of_ne (by
    intro e
    apply nonzero
    rw [eq,← e,Complex.ofReal_zero])
  exact ⟨u*v,hp',eq ▸ S.lim⟩

end PrimeOrb.BoxPole
end
#print axioms PrimeOrb.BoxPole.Data.center
#print axioms PrimeOrb.BoxPole.Data.boundary
#print axioms PrimeOrb.BoxPole.interval
#print axioms PrimeOrb.BoxPole.Multiplier.product
#print axioms PrimeOrb.BoxPole.transform_eq
#print axioms PrimeOrb.BoxPole.Data.transform_simple
#print axioms PrimeOrb.BoxPole.Data.strip_iff
#print axioms PrimeOrb.BoxPole.Data.real_pole

/- Abel limits -/
noncomputable section
namespace PrimeOrb.Boundary
open MeasureTheory Filter Set ProbabilityTheory Asymptotics
open PrimeOrb.Landau PrimeOrb.BoxPole
open scoped Topology ENNReal

variable {V : ℝ → ℝ} {b : ℝ} {p r : ℂ} {G : ℂ → ℂ}

def positiveMass (V : ℝ → ℝ) (σ : ℝ) :=
  ∫ t in Ici (0:ℝ), Real.exp (-σ*t) * max (V t) 0

lemma mass_eq (h : AEMeasurable V half) (σ : ℝ) :
    mgf delay (part V) σ = positiveMass V σ := by
  have ht : ∀ᵐ t ∂half, ENNReal.ofReal (max (V t) 0) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold mgf part
  rw [integral_withDensity_eq_integral_toReal_smul₀ (density_meas h) ht]
  unfold positiveMass
  apply integral_congr_ae
  filter_upwards with t
  simp only [delay,smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ (0:ℝ)),
    mul_neg,mul_comm]

/-- The right side depends only on the real part of the argument. -/
theorem comparison (hv : AEMeasurable V half)
    (pos : Right delay (part V) b) (neg : Right delay (part (-V)) b)
    (z : ℂ) (hz : b < z.re) :
    ‖laplace V z‖ ≤ 2*positiveMass V z.re - (laplace V (z.re:ℂ)).re := by
  have lhs := split_transform (z:=z) hv (pos.inside hz) (neg.inside hz)
  have rhs := split_transform (z:=(z.re:ℂ)) hv (pos.inside hz) (neg.inside hz)
  rw [lhs, rhs, Pi.sub_apply, Pi.sub_apply, Complex.sub_re, re_complexMGF_ofReal,
    re_complexMGF_ofReal, ← mass_eq hv]
  refine (norm_sub_le _ _).trans ?_
  have hh : ‖complexMGF delay (part V) z‖ ≤ mgf delay (part V) z.re := norm_complexMGF_le_mgf
  have hh' : ‖complexMGF delay (part (-V)) z‖ ≤ mgf delay (part (-V)) z.re := norm_complexMGF_le_mgf
  linarith

/-- On a horizontal approach we only need equality of punctured germs
in the open half-plane. This avoids assigning a value at a pole. -/
lemma horizontal (h : Simple G p r)
    (ha : AnalyticOnNhd ℂ (laplace V) {z | p.re < z.re})
    (he : ∀ z : ℂ, p.re < z.re → G =ᶠ[𝓝[≠] z] laplace V) :
    Tendsto (fun u : ℝ => (u:ℂ)*laplace V (p+u)) (𝓝[>] 0) (𝓝 r) := by
  have go : Tendsto (fun u : ℝ => p+u) (𝓝[>] 0) (𝓝[≠] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.const_add p).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have up : 0 < u := hu
      simp [up.ne']
  refine (h.lim.comp go).congr' ?_
  filter_upwards [go.eventually h.mer.eventually_analyticAt, self_mem_nhdsWithin] with u hu hu'
  have hz : p.re < (p+u).re := by simpa using (show 0 < u from hu')
  have eq : G (p+u) = laplace V (p+u) :=
    tendsto_nhds_unique_of_eventuallyEq
      (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((ha _ hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (he _ hz)
  simp only [Function.comp_apply,add_sub_cancel_left,eq]

/-- A vanishing Abel mean of the positive part annihilates every residue
on the boundary. Only the residue on the real axis needs a sign. -/
theorem abel (hv : AEMeasurable V half)
    (pos : Right delay (part V) b) (neg : Right delay (part (-V)) b)
    (ha : AnalyticOnNhd ℂ (laplace V) {z | b < z.re})
    (he : ∀ z : ℂ, b < z.re → G =ᶠ[𝓝[≠] z] laplace V)
    (hp : Tendsto (fun u => u * positiveMass V (b+u)) (𝓝[>] 0) (𝓝 0))
    {a : ℂ} (hra : Simple G (b:ℂ) a) (hs : 0 ≤ a.re)
    (line : p.re = b) (hr : Simple G p r) : r = 0 := by
  subst b
  have lim₁ := (horizontal hr ha he).norm
  have lim₂ := Complex.continuous_re.continuousAt.tendsto.comp (horizontal hra ha he)
  have hle : ‖r‖ ≤ 2 * 0 - a.re := by
    apply le_of_tendsto_of_tendsto lim₁ ((hp.const_mul 2).sub lim₂)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h : 0 < u := hu
    have m := mul_le_mul_of_nonneg_left
      (comparison hv pos neg (p+u) (by simpa using h)) h.le
    simp only [Complex.add_re,Complex.ofReal_re] at m
    simp only [Function.comp_apply,norm_mul,Complex.norm_real, Real.norm_of_nonneg h.le,
      Complex.re_ofReal_mul]
    rw [Complex.ofReal_add] at m
    linarith
  exact norm_le_zero_iff.mp (by linarith)

end PrimeOrb.Boundary
end
#print axioms PrimeOrb.Boundary.mass_eq
#print axioms PrimeOrb.Boundary.comparison
#print axioms PrimeOrb.Boundary.horizontal
#print axioms PrimeOrb.Boundary.abel

noncomputable section
namespace PrimeOrb.Boundary
open MeasureTheory Filter Set ProbabilityTheory Asymptotics
open PrimeOrb.Landau PrimeOrb.BoxPole
open scoped Topology
variable {V : ℝ → ℝ} {b : ℝ}

/-- An initial segment costs u times a fixed integral. The remaining
tail costs at most ε, with no loss depending on the truncation point. -/
lemma cap (hv : LocallyIntegrableOn V (Ici 0)) {ε T u : ℝ}
    (hu : 0 < u) (he : 0 ≤ ε)
    (hi : IntegrableOn (fun t => Real.exp (-(b+u)*t)*max (V t) 0) (Ici 0))
    (ht : ∀ t ≥ T, Real.exp (-b*t)*max (V t) 0 ≤ ε) :
    u * positiveMass V (b+u) ≤
      u * (∫ t in Icc (0:ℝ) T, Real.exp (-b*t)*max (V t) 0) + ε := by
  let f := fun t : ℝ => Real.exp (-b*t) * max (V t) 0
  let g := (Icc (0:ℝ) T).indicator f
  have hf (t : ℝ) : 0 ≤ f t := mul_nonneg (Real.exp_pos _).le (le_max_right ..)
  have ig : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    have hp := hv.integrableOn_compact_subset (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ hx => hx.1) isCompact_Icc
    exact IntegrableOn.continuousOn_mul (show ContinuousOn
      (fun t => Real.exp (-b*t)) (Icc (0:ℝ) T) by fun_prop) (Integrable.pos_part hp) isCompact_Icc
  have ie : IntegrableOn (fun t : ℝ => Real.exp (-u*t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (exp_neg_integrableOn_Ioi 0 hu)
  have cmp : positiveMass V (b+u) ≤
      ∫ t in Ici (0:ℝ), g t + ε*Real.exp (-u*t) := by
    apply setIntegral_mono_on hi (ig.integrableOn.add (ie.const_mul ε)) measurableSet_Ici
    intro t ht'
    have t0 : 0 ≤ t := ht'
    have en := (Real.exp_pos (-u*t)).le
    have step : Real.exp (-(b+u)*t) * max (V t) 0 = f t * Real.exp (-u*t) := by
      unfold f
      rw [neg_add,add_mul,Real.exp_add]
      ring
    rw [step,Pi.add_apply]
    rcases le_total T t with ge | le
    · exact (mul_le_mul_of_nonneg_right (ht t ge) en).trans
        (le_add_of_nonneg_left (indicator_nonneg (fun i _ => hf i) t))
    · rw [show g t = f t from indicator_of_mem (show t ∈ Icc (0:ℝ) T from ⟨t0,le⟩) f]
      exact (mul_le_of_le_one_right (hf t) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) t0))).trans
        (le_add_of_nonneg_right (mul_nonneg he en))
  have first : (∫ t in Ici (0:ℝ), g t) ≤ ∫ t in Icc (0:ℝ) T, f t := by
    rw [← integral_indicator measurableSet_Icc]
    exact setIntegral_le_integral ig (Eventually.of_forall (indicator_nonneg (fun i _ => hf i)))
  rw [integral_add ig.integrableOn (ie.const_mul ε),integral_const_mul,
    integral_Ici_eq_integral_Ioi (f:=fun t => Real.exp (-u*t)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hu)] at cmp
  have cancel : u * (ε * (-Real.exp (-u*0) / -u)) = ε := by
    rw [mul_zero,Real.exp_zero]
    field_simp
  exact (mul_le_mul_of_nonneg_left cmp hu.le).trans (by
    rw [mul_add,cancel]
    exact add_le_add_left (mul_le_mul_of_nonneg_left first hu.le) ε)

theorem mean_zero (hv : LocallyIntegrableOn V (Ici 0))
    (hi : ∀ σ : ℝ, b < σ → IntegrableOn
      (fun t => Real.exp (-σ*t)*max (V t) 0) (Ici 0))
    (little : Tendsto (fun t => Real.exp (-b*t)*max (V t) 0) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ => u * positiveMass V (b+u)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ha.trans_le (mul_nonneg (show 0 < u from hu).le
      (integral_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (le_max_right ..))))
  · intro ε he
    obtain ⟨T,hT⟩ := eventually_atTop.mp (little.eventually (eventually_lt_nhds (half_pos he)))
    let m := ∫ t in Icc (0:ℝ) T, Real.exp (-b*t)*max (V t) 0
    have sm : Tendsto (fun u : ℝ => u*m) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const m
    filter_upwards [self_mem_nhdsWithin, sm.eventually (eventually_lt_nhds (half_pos he))] with u hu h
    have up : 0 < u := hu
    have lt : u*m + ε/2 < ε := by linarith
    exact lt_of_le_of_lt (cap hv up (half_pos he).le (hi (b+u) (by linarith))
      (fun t ht => (hT t ht).le)) lt

end PrimeOrb.Boundary
end
#print axioms PrimeOrb.Boundary.cap
#print axioms PrimeOrb.Boundary.mean_zero
