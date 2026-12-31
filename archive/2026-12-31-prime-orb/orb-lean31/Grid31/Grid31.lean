import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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

noncomputable section
namespace OrbContinuous.Sign
open MeasureTheory Filter Set
open scoped Topology

/-- Cumulative step reading, with inclusive convention at each grid point.
The jumps may have either sign. -/
def cumulative (t u : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, if t n ≤ x then u n else 0

def pulse (z : ℂ) (a v : ℝ) :=
  (Ici a).indicator (fun x : ℝ => (v:ℂ) * Complex.exp (-z * (x:ℂ)))

variable {a v : ℝ} {z : ℂ}

theorem pulse_integrable (ha : 0 ≤ a) (hz : 0 < z.re) (v : ℝ) :
    Integrable (pulse z a v) PrimeOrb.Landau.half := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
  unfold IntegrableOn PrimeOrb.Landau.half
  rw [Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha)]
  apply Integrable.const_mul
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr
    (integrableOn_exp_mul_complex_Ioi (by simpa using hz) a)

theorem pulse_value (ha : 0 ≤ a) (hz : 0 < z.re) (v : ℝ) :
    z * (∫ x, pulse z a v x ∂PrimeOrb.Landau.half) = (v:ℂ)*Complex.exp (-z*(a:ℂ)) := by
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  unfold pulse PrimeOrb.Landau.half
  rw [integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha),
    integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_complex_Ioi (by simpa using hz),neg_div_neg_eq]
  field_simp

theorem pulse_norm (ha : 0 ≤ a) (hz : 0 < z.re) (v : ℝ) :
    (∫ x, ‖pulse z a v x‖ ∂PrimeOrb.Landau.half) = |v| * Real.exp (-z.re*a) / z.re := by
  have eq : (fun x => ‖pulse z a v x‖) =
      (Ici a).indicator (fun x : ℝ => |v| * Real.exp (-z.re*x)) := by
    ext x
    by_cases h : x ∈ Ici a
    · simp [pulse,h,Complex.norm_exp,Complex.mul_re]
    · simp [pulse,h]
  change (∫ x, (fun x => ‖pulse z a v x‖) x ∂PrimeOrb.Landau.half) = _
  rw [eq,PrimeOrb.Landau.half,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha),
    integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_Ioi (show -z.re < 0 by simpa using hz),neg_div_neg_eq,mul_div_assoc]

/-- The exact identity z ℒV = ∑ bₘ exp(−z tₘ). No smoothness or
spacing hypothesis is needed for this half of the sampling argument. -/
theorem step_transform (t u : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (hz : 0 < z.re)
    (hu : Summable (fun n => |u n| * Real.exp (-z.re*t n))) :
    HasSum (fun n => (u n : ℂ) * Complex.exp (-z*(t n:ℂ))) (z * PrimeOrb.Landau.laplace (cumulative t u) z) := by
  have hi := hasSum_integral_of_summable_integral_norm
    (fun n => pulse_integrable (ht n) hz (u n))
    (by simp_rw [fun n => pulse_norm (ht n) hz (u n)]; exact hu.div_const _)
  have he : PrimeOrb.Landau.laplace (cumulative t u) z =
      ∫ x, ∑' n, pulse z (t n) (u n) x ∂PrimeOrb.Landau.half := by
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro x
    change ((cumulative t u x : ℝ):ℂ) * Complex.exp (-(z * x)) = _
    rw [cumulative,Complex.ofReal_tsum,← tsum_mul_right]
    apply tsum_congr
    intro n
    by_cases h : t n ≤ x <;> simp [pulse,mem_Ici,h,neg_mul]
  rw [he]
  simpa only [fun n => pulse_value (ht n) hz (u n)] using hi.mul_left z

#print axioms pulse_integrable
#print axioms pulse_value
#print axioms pulse_norm
#print axioms step_transform
end OrbContinuous.Sign
namespace OrbContinuous.Sign
open Real Filter Set

/-- Zero-based indexing starts the paper's positive integer m at n+1. -/
def time (s : ℝ) (n : ℕ) := s * log ((n:ℝ)+1)
def inc (s : ℝ) (n : ℕ) := time s (n+1) - time s n
def jumps (s : ℝ) (f : ℝ → ℝ) (n : ℕ) := inc s n * f (time s n)

theorem time_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 ≤ time s n :=
  mul_nonneg hs.le (log_nonneg (by simp))

theorem inc_bounds {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 ≤ inc s n ∧ inc s n ≤ s / ((n:ℝ)+1) := by
  unfold inc time
  push_cast
  rw [← mul_sub, ← log_div (by positivity) (by positivity)]
  have h : ((n:ℝ)+1+1)/(n+1) = 1 + 1/((n:ℝ)+1) := by field_simp
  rw [h]
  constructor
  · exact mul_nonneg hs.le (log_nonneg (le_add_of_nonneg_right (by positivity)))
  · have h' := log_le_sub_one_of_pos (show 0 < 1 + 1/((n:ℝ)+1) by positivity)
    rw [show s/((n:ℝ)+1) = s * (1/((n:ℝ)+1)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hs.le

theorem jump_sum {s α C : ℝ} (hs : 0 < s) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t)) {z : ℂ}
    (_hz : 0 < z.re) (hz' : α < z.re) :
    Summable (fun n => |jumps s f n| * exp (-z.re*time s n)) := by
  let p := 1 + s * (z.re - α)
  have hp : 1 < p := by unfold p; linarith [mul_pos hs (sub_pos.mpr hz')]
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.mul_left (s*C))
  intro n
  obtain ⟨hl,hu⟩ := inc_bounds hs n
  dsimp only [jumps]
  rw [abs_mul,abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu (hf _ (time_nonneg hs n))
    (abs_nonneg _) (by positivity)) (exp_pos _).le).trans ?_
  have h1 : 0 < (n:ℝ)+1 := by positivity
  simp only [p,time,Real.rpow_def_of_pos h1]
  rw [show log ((n:ℝ)+1)*(1+s*(z.re-α)) =
      log ((n:ℝ)+1) - (α*(s*log ((n:ℝ)+1)) + -z.re*(s*log ((n:ℝ)+1))) by ring,
      Real.exp_sub,Real.exp_log h1,Real.exp_add]
  exact le_of_eq (by rw [inv_div]; ring)

theorem grid_transform {s α C : ℝ} (hs : 0 < s) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t)) {z : ℂ}
    (hz : 0 < z.re) (hz' : α < z.re) :
    HasSum (fun n => (jumps s f n : ℂ) * Complex.exp (-z*(time s n:ℂ)))
      (z * PrimeOrb.Landau.laplace (cumulative (time s) (jumps s f)) z) := by
  exact step_transform _ _ (time_nonneg hs) hz (jump_sum hs f hf hz hz')

#print axioms jump_sum
#print axioms time_nonneg
#print axioms inc_bounds
#print axioms grid_transform
end OrbContinuous.Sign



namespace OrbContinuous.Sign
open Real Filter Set MeasureTheory Asymptotics
open scoped Topology
set_option maxHeartbeats 900000
def cells (s : ℝ) (n : ℕ) := Ico (time s n) (time s (n+1))
def pref (u : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), u i
def pay (s σ : ℝ) (u : ℕ → ℝ) (x : ℝ) :=
  exp (-σ*x)*max (cumulative (time s) u x) 0
variable {s σ : ℝ}

lemma strict (hs : 0 < s) : StrictMono (time s) := by
  intro i j h
  unfold time
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity)
    (by gcongr)) hs

lemma unbounded (hs : 0 < s) (M : ℝ) : ∃ n, M < time s n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (M/s))
  have h' := Real.log_lt_log (exp_pos _) (show exp (M/s) < (n:ℝ)+1 by linarith)
  rw [Real.log_exp,div_lt_iff₀ hs] at h'
  exact ⟨n,by unfold time; linarith⟩

theorem cover (hs : 0 < s) : ⋃ n, cells s n = Ici 0 := by
  have he : ¬BddAbove (Set.range (time s)) := by
    rintro ⟨M,hM⟩
    obtain ⟨n,hn⟩ := unbounded hs M
    exact hn.not_ge (hM (Set.mem_range_self n))
  have h := iUnion_Ico_map_succ_eq_Ici (fun n => (strict hs).monotone (bot_le : (⊥:ℕ) ≤ n)) he
  change (⋃ n, cells s n) = Ici (time s 0) at h
  simpa [show time s 0 = 0 by simp [time]] using h

lemma truncate_at (hs : 0 < s) (u : ℕ → ℝ) {n : ℕ} {x : ℝ} (hx : x < time s n) :
    cumulative (time s) u x = ∑ i ∈ Finset.range n, if time s i ≤ x then u i else 0 := by
  apply tsum_eq_sum
  intro i hi
  exact ite_eq_right (hx.trans_le ((strict hs).monotone (not_lt.mp (mt Finset.mem_range.mpr hi)))).not_ge

theorem on_cell (hs : 0 < s) (u : ℕ → ℝ) {n : ℕ} {x : ℝ} (hx : x ∈ cells s n) :
    cumulative (time s) u x = pref u n := by
  rw [truncate_at hs u hx.2,pref]
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left (((strict hs).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hx.1)

theorem local_step (hs : 0 < s) (u : ℕ → ℝ) :
    LocallyIntegrableOn (cumulative (time s) u) (Ici 0) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro k _ hk
  obtain ⟨M,hM⟩ := hk.bddAbove
  obtain ⟨n,hn⟩ := unbounded hs M
  have hi : Integrable (fun x => ∑ i ∈ Finset.range n,
      if time s i ≤ x then u i else 0) (volume.restrict k) := by
    have : IsFiniteMeasure (volume.restrict k) := ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    apply integrable_finsetSum
    intro i _
    exact (integrable_const (u i)).indicator (measurableSet_Ici (a := time s i))
  exact hi.congr (by filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
                     exact (truncate_at hs u ((hM hx).trans_lt hn)).symm)

theorem step_growth (hs : 0 < s) (u : ℕ → ℝ) (hσ : 0 < σ)
    (hu : Summable (fun n => |u n| *exp (-σ*time s n))) :
    cumulative (time s) u =O[atTop] (fun x => exp (σ*x)) := by
  refine isBigO_iff.mpr ⟨∑' n, |u n| *exp (-σ*time s n),Eventually.of_forall ?_⟩
  intro x
  obtain ⟨n,hn⟩ := unbounded hs x
  rw [truncate_at hs u hn,Real.norm_of_nonneg (exp_pos _).le]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hu.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)) (exp_pos _).le))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split
  next h =>
    rw [Real.norm_eq_abs,mul_assoc,← exp_add]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr (by nlinarith))
  next => rw [norm_zero]; positivity

#print axioms cover
#print axioms on_cell
#print axioms local_step
#print axioms step_growth

theorem cell_int (hs : 0 < s) (u : ℕ → ℝ) (σ : ℝ) (n : ℕ) :
    IntegrableOn (pay s σ u) (cells s n) := by
  have h : IntegrableOn (fun x : ℝ => exp (-σ*x)*max (pref u n) 0) (cells s n) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
  refine h.congr_fun ?_ measurableSet_Ico
  intro x hx
  simp only [pay,on_cell hs u hx]

theorem cell_bound (hs : 0 < s) (hσ : 0 < σ) (u : ℕ → ℝ) (n : ℕ) :
    (∫ x in cells s n, ‖pay s σ u x‖) ≤
    s / ((n:ℝ)+1) * exp (-σ*time s n) * max (pref u n) 0 := by
  let A := exp (-σ*time s n)*max (pref u n) 0
  have hp : 0 ≤ A := by unfold A; positivity
  have hi : ∀ᵐ x ∂volume.restrict (cells s n), ‖‖pay s σ u x‖‖ ≤ A := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := cells s n) measurableSet_Ico] with x hx
    rw [norm_norm,pay,on_cell hs u hx,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hσ.le))) (le_max_right _ _)
  have h := norm_setIntegral_le_of_norm_le_const_ae (by unfold cells; simp) hi
  rw [Real.norm_eq_abs] at h
  refine (le_trans (le_abs_self _) h).trans ?_
  rw [cells,Real.volume_real_Ico_of_le ((strict hs).monotone (Nat.le_succ n)),mul_comm A]
  rw [mul_assoc (s / _)]
  exact mul_le_mul_of_nonneg_right (inc_bounds hs n).2 hp

def costs (s σ : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  s / ((n:ℝ)+1) * exp (-σ*time s n) * max (pref u n) 0

theorem paid (hs : 0 < s) (hσ : 0 < σ) (u : ℕ → ℝ)
    (hu : Summable (costs s σ u)) : IntegrableOn (pay s σ u) (Ici 0) := by
  rw [← cover hs]
  exact integrableOn_iUnion_of_summable_integral_norm (cell_int hs u σ)
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (cell_bound hs hσ u) hu)

open PrimeOrb.Landau
/-- Apply the signed theorem to a meromorphic continuation of the sampled
series divided by z. The Laplace identity and exponential growth are derived. -/
theorem no_poles {α C b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t))
    (hr : ∀ σ : ℝ, b < σ → Summable (costs s σ (jumps s f)))
    (G : ℂ → ℂ) (hm : MeromorphicOn G {z | b < z.re})
    (hg : ∀ z : ℂ, max α 0 < z.re →
      HasSum (fun n => (jumps s f n : ℂ) * Complex.exp (-z*(time s n:ℂ))) (z * G z))
    (hp : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ))) :
    (∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z) ∧
    AnalyticOnNhd ℂ (laplace (cumulative (time s) (jumps s f))) {z | b < z.re} ∧
    (∀ z : ℂ, b < z.re → G =ᶠ[𝓝[≠] z] laplace (cumulative (time s) (jumps s f))) := by
  let d := max α 0 + 1
  have hd : 0 < d := by unfold d; linarith [le_max_right α (0:ℝ)]
  have ha : α < d := by unfold d; linarith [le_max_left α (0:ℝ)]
  refine positive_part (c := max α 0) (local_step hs _)
    (step_growth hs _ hd (jump_sum (z := d) hs f hf hd ha)) hm ?_ hp
    (fun t ht => paid hs (hb.trans_lt ht) _ (hr t ht))
  intro z hz
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hz
  have hn : z ≠ 0 := by intro h; simp [h] at h2
  exact mul_left_cancel₀ hn ((hg z hz).unique (grid_transform hs f hf h2 h1))

#print axioms cell_int
#print axioms cell_bound
#print axioms paid
#print axioms no_poles

/-- m = n+1. The average here is over M ≤ m < 2M. -/
def row (u : ℕ → ℝ) (M : ℕ) :=
  (∑ n ∈ Finset.Ico (M-1) (2*M-1), max (pref u n) 0) / M

lemma row_cost (hs : 0 < s) (hσ : 0 < σ) (u : ℕ → ℝ) (M : ℕ) (hM : 0 < M) :
    ∑ n ∈ Finset.Ico (M-1) (2*M-1), costs s σ u n ≤
      s * exp (-σ*(s*log M)) * row u M := by
  have hM' : 0 < (M:ℝ) := by positivity
  refine (Finset.sum_le_sum (g := fun n =>
    s/(M:ℝ) * exp (-σ*(s*log M)) * max (pref u n) 0) ?_).trans ?_
  · intro n hn
    have h := (Finset.mem_Ico.mp hn).1
    have he : (M:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show M ≤ n+1 by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_left hs.le hM' he)
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (mul_le_mul_of_nonneg_left (Real.log_le_log hM' he) hs.le) (by linarith)))
        (by positivity) (by positivity)) (le_max_right _ _)
  · rw [← Finset.mul_sum,row]
    exact le_of_eq (by ring)

theorem dyadic (hs : 0 < s) (hσ : 0 < σ) (u : ℕ → ℝ)
    {B β : ℝ} (hB : 0 ≤ B) (hβ : β < σ)
    (hU : ∀ k : ℕ, row u (2^k) ≤ B * exp (β*(s*log ((2:ℝ)^k)))) :
    Summable (costs s σ u) := by
  let r := exp ((β-σ)*s*log 2)
  have hr : r < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hβ) hs) (log_pos (by norm_num)))
  have hp : 0 ≤ r := (exp_pos _).le
  have hh := (summable_geometric_of_lt_one hp hr).mul_left (s*B)
  have h (k : ℕ) :
      ∑ n ∈ Finset.range (2^k-1), costs s σ u n ≤
      ∑ j ∈ Finset.range k, s*B*r^j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_comm (2^k:ℕ), ← Finset.sum_range_add_sum_Ico _
        (show 2^k-1 ≤ 2*2^k-1 by omega), Finset.sum_range_succ (f := fun j => s*B*r^j)]
      refine add_le_add ih ((row_cost hs hσ u _ (by positivity)).trans ?_)
      push_cast
      refine (mul_le_mul_of_nonneg_left (hU k) (by positivity : 0 ≤ s * exp (-σ*(s*log ((2:ℝ)^k))))).trans ?_
      unfold r
      rw [log_pow,← Real.exp_natCast_mul]
      rw [show (k:ℝ)*((β-σ)*s*log 2) = -σ*(s*((k:ℝ)*log 2)) + β*(s*((k:ℝ)*log 2)) by ring,exp_add]
      exact le_of_eq (by ring)
  have hn (n) : 0 ≤ costs s σ u n := by unfold costs; positivity
  refine summable_of_sum_range_le hn (c := ∑' j : ℕ, s*B*r^j) ?_
  intro n
  have hi : n < 2^n := Nat.lt_two_pow_self
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    (show n ≤ 2^n-1 by omega)) (fun i _ _ => hn i)).trans
      ((h n).trans (hh.sum_le_tsum _ (fun _ _ => by positivity)))

#print axioms row_cost
#print axioms dyadic

def kernel (f : ℝ → ℝ) (z : ℂ) (x : ℝ) := (f x:ℂ) * Complex.exp (-(z*x))
def err (s : ℝ) (f : ℝ → ℝ) (z : ℂ) (n : ℕ) :=
  (jumps s f n:ℂ) * Complex.exp (-z*(time s n:ℂ)) -
    ∫ x in cells s n, kernel f z x

theorem err_sum {α C : ℝ} (hs : 0 < s) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t)) {z : ℂ}
    (hz : 0 < z.re) (hz' : α < z.re)
    (hi : IntegrableOn (kernel f z) (Ici 0)) :
    HasSum (err s f z)
      (z * laplace (cumulative (time s) (jumps s f)) z - laplace f z) := by
  rw [← cover hs] at hi
  have hd : Pairwise (fun i j => Disjoint (cells s i) (cells s j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h|h
    · exact hx.2.not_ge (((strict hs).monotone h).trans hy.1)
    · exact hy.2.not_ge (((strict hs).monotone h).trans hx.1)
  have h := hasSum_integral_iUnion (s := cells s) (fun _ => measurableSet_Ico) hd hi
  rw [cover hs] at h
  exact (grid_transform hs f hf hz hz').sub h

theorem err_bound (hs : 0 < s) (f : ℝ → ℝ) (z : ℂ) (n : ℕ) {D : ℝ}
    (hD : 0 ≤ D) (hi : IntegrableOn (kernel f z) (cells s n))
    (hl : ∀ x ∈ cells s n, ‖kernel f z (time s n) - kernel f z x‖ ≤ D * (x-time s n)) :
    ‖err s f z n‖ ≤ D * inc s n ^ 2 := by
  have he : (∫ _x in cells s n, kernel f z (time s n)) =
      (jumps s f n:ℂ) * Complex.exp (-z*(time s n:ℂ)) := by
    rw [setIntegral_const,cells,Real.volume_real_Ico_of_le ((strict hs).monotone (Nat.le_succ n)),
      Complex.real_smul,jumps,inc,kernel,Complex.ofReal_mul,neg_mul,mul_assoc]
  have hfin : volume (cells s n) < ⊤ := by unfold cells; simp
  have hc : IntegrableOn (fun _ => kernel f z (time s n)) (cells s n) :=
    integrableOn_const hfin.ne
  rw [err,← he,← integral_sub hc hi]
  have hb : ∀ x ∈ cells s n, ‖kernel f z (time s n) - kernel f z x‖ ≤ D * inc s n :=
    fun x hx => (hl x hx).trans (mul_le_mul_of_nonneg_left (sub_le_sub hx.2.le le_rfl) hD)
  refine (norm_setIntegral_le_of_norm_le_const hfin hb).trans ?_
  rw [cells,Real.volume_real_Ico_of_le ((strict hs).monotone (Nat.le_succ n)),inc]
  exact le_of_eq (by ring)

theorem transfer {α C b B : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t))
    (hU : ∀ k : ℕ, row (jumps s f) (2^k) ≤ B * exp (b*(s*log ((2:ℝ)^k))))
    (hi : ∀ z : ℂ, max α 0 < z.re → IntegrableOn (kernel f z) (Ici 0))
    (G : ℂ → ℂ) (hm : MeromorphicOn G {z | b < z.re})
    (hg : ∀ z : ℂ, max α 0 < z.re → z*G z = laplace f z + ∑' n, err s f z n)
    (hp : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ))) :
    ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z := by
  refine (no_poles hs hb f hf (fun σ hσ => dyadic hs (hb.trans_lt hσ) _ hB hσ hU)
    G hm ?_ hp).1
  intro z hz
  obtain ⟨ha,hz'⟩ := max_lt_iff.mp hz
  rw [hg z hz,(err_sum hs f hf hz' ha (hi z hz)).tsum_eq,
    show laplace f z + (z * laplace (cumulative (time s) (jumps s f)) z - laplace f z) =
      z * laplace (cumulative (time s) (jumps s f)) z by ring]
  exact grid_transform hs f hf hz' ha

#print axioms err_sum
#print axioms err_bound
#print axioms transfer

/-- Absolute convergence beyond the improved abscissa, for local
Lipschitz constants with the indicated exponential dependence. -/
theorem err_summable (hs : 0 < s) {α D : ℝ} (hd : 0 ≤ D)
    (f : ℝ → ℝ) (z : ℂ) (hz : α - 1/s < z.re)
    (hi : ∀ n, IntegrableOn (kernel f z) (cells s n))
    (hl : ∀ n, ∀ x ∈ cells s n, ‖kernel f z (time s n) - kernel f z x‖ ≤
      D * exp ((α-z.re)*time s n) * (x-time s n)) :
    Summable (err s f z) := by
  let p := 2 - (α-z.re)*s
  have hp : 1 < p := by
    have h : α-z.re < 1/s := by linarith
    unfold p
    linarith [(lt_div_iff₀ hs).mp h]
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine (h.mul_left (D*s^2)).of_norm_bounded ?_
  intro n
  refine (err_bound hs f z n (by positivity) (hi n) (hl n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inc_bounds hs n).1
    (inc_bounds hs n).2 2) (by positivity : 0 ≤ D * exp ((α-z.re)*time s n))).trans ?_
  have h1 : 0 < (n:ℝ)+1 := by positivity
  simp only [p,time,Real.rpow_def_of_pos h1]
  rw [show log ((n:ℝ)+1)*(2-(α-z.re)*s) =
    (2:ℕ)*log ((n:ℝ)+1) - (α-z.re)*(s*log ((n:ℝ)+1)) by push_cast; ring,
    Real.exp_sub,Real.exp_natCast_mul,Real.exp_log h1,inv_div,div_pow]
  exact le_of_eq (by ring)

#print axioms err_summable

/-- A uniform cumulative cutoff error is paid once in a dyadic mean.
S is indexed by m ≥ 1, while the jump prefix uses n = m−1. -/
theorem cutoff (u : ℕ → ℝ) (S : ℕ → ℝ) (E : ℝ)
    (h : ∀ n, pref u n ≤ S (n+1) + E) (hE : 0 ≤ E)
    (M : ℕ) (hM : 0 < M) :
    row u M ≤ (∑ m ∈ Finset.Ico M (2*M), max (S m) 0) / M + E := by
  have he : ∑ n ∈ Finset.Ico (M-1) (2*M-1), max (S (n+1)) 0 =
      ∑ m ∈ Finset.Ico M (2*M), max (S m) 0 := by
    apply Finset.sum_bij' (fun n _ => n+1) (fun m _ => m-1) <;>
      intros <;> simp only [Finset.mem_Ico] at * <;> first | rfl | omega
  have ht : (Finset.Ico (M-1) (2*M-1)).card = M := by rw [Nat.card_Ico]; omega
  unfold row
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n _ =>
    show max (pref u n) 0 ≤ max (S (n+1)) 0 + E from
      max_le ((h n).trans (add_le_add (le_max_left _ _) le_rfl))
        (add_nonneg (le_max_right _ _) hE))) (by positivity : 0 ≤ (M:ℝ))).trans ?_
  rw [Finset.sum_add_distrib,he,Finset.sum_const,ht,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ (by positivity : (M:ℝ) ≠ 0)]

#print axioms cutoff
theorem finite_transfer {α C b B : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t))
    (S : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (hc : ∀ n, pref (jumps s f) n ≤ S (n+1) + E)
    (hU : ∀ k : ℕ, (∑ m ∈ Finset.Ico (2^k) (2*2^k), max (S m) 0) / ((2:ℝ)^k)
      ≤ B * exp (b*(s*log ((2:ℝ)^k))))
    (hi : ∀ z : ℂ, max α 0 < z.re → IntegrableOn (kernel f z) (Ici 0))
    (G : ℂ → ℂ) (hm : MeromorphicOn G {z | b < z.re})
    (hg : ∀ z : ℂ, max α 0 < z.re → z*G z = laplace f z + ∑' n, err s f z n)
    (hp : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ))) :
    ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z := by
  refine transfer hs hb (add_nonneg hB he) f hf ?_ hi G hm hg hp
  intro k
  refine (cutoff _ S E hc he (2^k) (by positivity)).trans ?_
  push_cast
  rw [add_mul]
  refine add_le_add (hU k) (le_mul_of_one_le_right he (Real.one_le_exp_iff.mpr ?_))
  exact mul_nonneg hb (mul_nonneg hs.le (Real.log_nonneg (one_le_pow₀ (by norm_num))))

#print axioms finite_transfer
end OrbContinuous.Sign
end

