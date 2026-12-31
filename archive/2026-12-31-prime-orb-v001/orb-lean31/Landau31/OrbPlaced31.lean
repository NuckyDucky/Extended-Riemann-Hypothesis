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
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Chebyshev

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

/- Logarithmic blocks -/
namespace PrimeOrb.Block31
open MeasureTheory Filter Set Real
noncomputable section

def W (V : ℝ → ℝ) (σ u : ℝ) := exp (-σ*u) * max (V u) 0

theorem compactWeight {V : ℝ → ℝ} (h : LocallyIntegrableOn V (Ici 0))
    (σ t d : ℝ) (ht : 0 ≤ t) : IntegrableOn (W V σ) (Icc t (t+d)) := by
  have hv := h.integrableOn_compact_subset
    (show Icc t (t+d) ⊆ Ici 0 from fun _ hx => ht.trans hx.1) isCompact_Icc
  have hp : IntegrableOn (fun x => max (V x) 0) (Icc t (t+d)) := Integrable.pos_part hv
  exact IntegrableOn.continuousOn_mul
    (show ContinuousOn (fun x => exp (-σ*x)) (Icc t (t+d)) by fun_prop) hp isCompact_Icc

theorem blockBound {V : ℝ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    {t d b σ B : ℝ} (hd : 0 < d)
    (hw : IntegrableOn (W V σ) (Icc t (t+d)))
    (hi : IntegrableOn (fun u => (max (V u) 0)^j) (Ioc t (t+d)))
    (hb : (∫ u in Ioc t (t+d), (max (V u) 0)^j) ≤ exp (j*b*t)*B) :
    (∫ u in Icc t (t+d), ‖W V σ u‖) ≤ exp (|σ| *d)*exp ((b-σ)*t)*(d+B) := by
  let a := exp (|σ| *d)*exp ((b-σ)*t)
  have ha : 0 < a := by unfold a; positivity
  let g (u : ℝ) := (max (V u) 0)^j
  have hg : IntegrableOn g (Ioc t (t+d)) := hi
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc t (t+d)) :=
    (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_Icc_eq_integral_Ioc]
  refine le_trans (integral_mono_ae ((hw.mono_set Ioc_subset_Icc_self).norm)
    ((h1.add (hg.const_mul (exp (-(j*b*t))))).const_mul a) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change ‖W V σ u‖ ≤ a * (1 + exp (-(j*b*t))*g u)
    have he : exp (-σ*u) ≤ a * exp (-(b*t)) := by
      unfold a
      rw [← exp_add,← exp_add,exp_le_exp]
      have hx := mul_le_mul_of_nonneg_right (neg_le_abs σ) (sub_nonneg.mpr hu.1.le)
      nlinarith [mul_le_mul_of_nonneg_left (show u-t ≤ d by linarith [hu.2]) (abs_nonneg σ)]
    let z := exp (-(b*t)) * max (V u) 0
    have hz : 0 ≤ z := mul_nonneg (exp_pos _).le (le_max_right _ _)
    have hz' : z ≤ 1+z^j := by
      rcases le_total z 1 with h|h
      · exact h.trans (le_add_of_nonneg_right (pow_nonneg hz _))
      · exact (show z ≤ z^j by simpa using pow_le_pow_right₀ h hj).trans
          (le_add_of_nonneg_left zero_le_one)
    have eq : z^j = exp (-(j*b*t))*g u := by
      unfold z g
      rw [mul_pow,← exp_natCast_mul]
      ring_nf
    rw [eq] at hz'
    rw [W,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (le_max_right _ _))]
    exact (mul_le_mul_of_nonneg_right he (le_max_right _ _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz' ha.le)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add h1 (hg.const_mul _),integral_const_mul,
      setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : t ≤ t+d),smul_eq_mul,mul_one]
    have hq := mul_le_mul_of_nonneg_left hb (exp_pos (-(j*b*t))).le
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hq
    rw [show t+d-t=d by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) ha.le

theorem weighted {V : ℝ → ℝ} (hv : LocallyIntegrableOn V (Ici 0))
    {j : ℕ} (hj : 1 ≤ j) {β C k d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ t : ℝ in atTop,
      IntegrableOn (fun u => (max (V u) 0)^j) (Ioc t (t+d)) ∧
      (∫ u in Ioc t (t+d), (max (V u) 0)^j) ≤ C * exp (j*(β-1)*t) * t^k)
    (σ : ℝ) (hs : β-1 < σ) : IntegrableOn (W V σ) (Ici 0) := by
  let b := β-1
  let r := (σ-b)/2
  have hr : 0 < r := by unfold r b; linarith
  let t (n : ℕ) := (n:ℝ)*d
  let s (n : ℕ) := Icc (t n) (t n+d)
  have ht (n : ℕ) : 0 ≤ t n := by unfold t; positivity
  have hi : ∀ n, IntegrableOn (W V σ) (s n) :=
    fun n => compactWeight hv σ _ _ (ht n)
  have hu : Ici (0:ℝ) ⊆ ⋃ n, s n := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌊x/d⌋₊,?_,?_⟩
    · exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
    · have he := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))
      unfold t
      linarith
  refine (integrableOn_iUnion_of_summable_integral_norm hi ?_).mono_set hu
  have hq : exp (-r*d) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  apply ((summable_geometric_of_lt_one (exp_pos _).le hq).mul_left
    (exp (|σ| *d)*(d+ |C|))).of_norm_bounded_eventually_nat
  have htend : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hm := (isLittleO_rpow_exp_pos_mul_atTop k hr).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [htend.eventually h,htend.eventually hm] with n hn hn'
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hb : (∫ u in Ioc (t n) (t n+d), (max (V u) 0)^j) ≤
      exp (j*b*t n)*(|C| * exp (r*t n)) := by
    refine hn.2.trans ?_
    change ‖(t n)^k‖ ≤ 1 * ‖exp (r*t n)‖ at hn'
    rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hn'
    rw [mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self C)
      ((le_abs_self _).trans hn') (Real.rpow_nonneg (ht n) _) (abs_nonneg C)) (exp_pos _).le
  refine (blockBound hj hd (hi n) hn.1 hb).trans ?_
  have he : 1 ≤ exp (r*t n) := one_le_exp_iff.mpr (mul_nonneg hr.le (ht n))
  calc
    _ ≤ exp (|σ| *d)*exp ((b-σ)*t n)*((d+ |C|)*exp (r*t n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ = _ := by
      rw [show exp (|σ| *d)*exp ((b-σ)*t n)*((d+ |C|)*exp (r*t n)) =
        exp (|σ| *d)*(d+ |C|)*(exp ((b-σ)*t n)*exp (r*t n)) by ring,
        ← exp_add,← exp_natCast_mul]
      unfold t r
      ring_nf

/-- WindowChoice §26.2, with the original measure dx/x. -/
theorem dyadic {V : ℝ → ℝ} (hv : LocallyIntegrableOn V (Ici 0))
    {j : ℕ} (hj : 1 ≤ j) {β C k : ℝ}
    (h : ∀ᶠ Z : ℝ in atTop,
      IntegrableOn (fun x => (max (V (log x)) 0)^j / x) (Ioc Z (2*Z)) ∧
      (∫ x in Ioc Z (2*Z), (max (V (log x)) 0)^j / x) ≤
        C * Z^(-(j:ℝ)*(1-β)) * (log Z)^k)
    (σ : ℝ) (hs : β-1 < σ) :
    IntegrableOn (fun u => exp (-σ*u)*max (V u) 0) (Ici 0) := by
  refine weighted hv hj (β:=β) (C:=C) (k:=k) (log_pos (by norm_num : (1:ℝ)<2)) ?_ σ hs
  filter_upwards [tendsto_exp_atTop.eventually h] with t ht
  let f (x : ℝ) := (max (V (log x)) 0)^j / x
  have eq : (fun u => exp u • f (exp u)) = (fun u => (max (V u) 0)^j) := by
    funext u
    unfold f
    rw [smul_eq_mul,log_exp,mul_div_cancel₀ _ (exp_pos u).ne']
  have im : exp '' Ioc t (t+log 2) = Ioc (exp t) (2*exp t) := by
    rw [image_exp_Ioc,exp_add,exp_log (by norm_num : (0:ℝ)<2),mul_comm]
  have hd : ∀ x ∈ Ioc t (t+log 2), HasDerivWithinAt exp (exp x) (Ioc t (t+log 2)) x :=
    fun x _ => (hasDerivAt_exp x).hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioc hd (exp_strictMono.monotone.monotoneOn _) f
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioc hd (exp_strictMono.monotone.monotoneOn _) f
  rw [im,eq] at hi he
  refine ⟨hi.mp ht.1,?_⟩
  rw [← he]
  refine ht.2.trans_eq ?_
  rw [log_exp,Real.rpow_def_of_pos (exp_pos _),log_exp]
  ring_nf

#print axioms dyadic
#print axioms compactWeight
#print axioms blockBound
#print axioms weighted
end
end PrimeOrb.Block31

/- The two integrations -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace PrimeOrb.Box26
open PrimeOrb.Landau
def E (w : Nat.Primes → ℝ) (c t : ℝ) :=
  (∑' p : Nat.Primes, if t ≤ Real.log (p.val:ℝ) ∧ Real.log (p.val:ℝ) < t+c then w p else 0) - c
def G (w : Nat.Primes → ℝ) (c Q t : ℝ) :=
  ∫ v in (0:ℝ)..Q, E w c (t+v)
def L (p : Nat.Primes) := Real.log (p.val:ℝ)
def mass (p : Nat.Primes) := Real.exp (-2*L p)
def step (w : Nat.Primes → ℝ) (p : Nat.Primes) (t : ℝ) :=
  if L p < t then w p else 0
def S (w : Nat.Primes → ℝ) (t : ℝ) := ∑' p, step w p t
def move (a : ℝ) (V : ℝ → ℝ) (t : ℝ) := V (t+a)
def prim (V : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, V u
structure Reg (d : ℝ) (V : ℝ → ℝ) : Prop where
  hd : 0 ≤ d
  meas : Measurable V
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖V t‖ ≤ K * Real.exp (d*|t|)
variable {d : ℝ} {V W : ℝ → ℝ} {w : Nat.Primes → ℝ} {c Q : ℝ}
lemma Reg.loc (h : Reg d V) : LocallyIntegrable V volume := by
  obtain ⟨K,hk,b⟩ := h.bound
  have hc : Continuous (fun t : ℝ => K*Real.exp (d*|t|)) := by fun_prop
  exact hc.locallyIntegrable.mono h.meas.aestronglyMeasurable
    (Eventually.of_forall fun t => (b t).trans (le_abs_self _))
lemma Reg.int (h : Reg d V) (a b : ℝ) : IntervalIntegrable V volume a b :=
  intervalIntegrable_iff.mpr ((h.loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
lemma Reg.growth (h : Reg d V) (hr : d ≤ 3) :
    V =O[atTop] (fun t => Real.exp (3*t)) := by
  obtain ⟨K,hk,b⟩ := h.bound
  refine isBigO_iff.mpr ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine (b t).trans ?_
  rw [abs_of_nonneg ht, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht)) hk
lemma Reg.sub (h : Reg d V) (g : Reg d W) : Reg d (V-W) := by
  obtain ⟨K,hk,b⟩ := h.bound
  obtain ⟨M,hm,f⟩ := g.bound
  refine ⟨h.hd,h.meas.sub g.meas,K+M,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b t) (f t))
lemma Reg.shift (h : Reg d V) (a : ℝ) : Reg d (move a V) := by
  obtain ⟨K,hk,b⟩ := h.bound
  refine ⟨h.hd,h.meas.comp (measurable_id.add measurable_const),
    K*Real.exp (d*|a|),by positivity,fun t => ?_⟩
  refine (b (t+a)).trans ?_
  rw [mul_assoc,← Real.exp_add,add_comm (d*|a|),← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_add_le t a) h.hd)) hk
lemma Reg.primitive (h : Reg d V) : Reg (d+1) (prim V) := by
  obtain ⟨K,hk,b⟩ := h.bound
  refine ⟨add_nonneg h.hd zero_le_one,(intervalIntegral.continuous_primitive h.int 0).measurable,
    K,hk,fun t => ?_⟩
  have ht : ∀ u ∈ uIoc 0 t, ‖V u‖ ≤ K * Real.exp (d*|t|) := by
    intro u hu
    have hu' : |u| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)
    exact (b u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu' h.hd)) hk)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ht).trans ?_
  rw [sub_zero,add_mul,one_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (show |t| ≤ Real.exp |t| by linarith [Real.add_one_le_exp |t|]) (by positivity)
lemma mass_sum : Summable mass := by
  refine (Nat.Primes.summable_rpow.mpr (by norm_num : (-2:ℝ)< -1)).congr fun p => ?_
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [Real.rpow_def_of_pos hp,mul_comm]
  rfl
def Weights (w : Nat.Primes → ℝ) :=
  ∀ p, 0 ≤ w p ∧ w p ≤ 6*Real.log (p.val:ℝ)/(p.val:ℝ)
lemma Weights.unit (hw : Weights w) (p : Nat.Primes) : ‖w p‖ ≤ 6 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hw p).1]
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  exact (hw p).2.trans ((div_le_iff₀ hp).mpr (by linarith [Real.log_le_self hp.le]))
lemma step_bound (hw : Weights w) (t : ℝ) (p : Nat.Primes) :
    ‖step w p t‖ ≤ mass p * (6*Real.exp (2*|t|)) := by
  unfold step mass
  split_ifs with h
  · refine (hw.unit p).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by linarith [le_abs_self t]))
  · rw [norm_zero]; positivity
lemma step_sum (hw : Weights w) (t : ℝ) : Summable fun p => step w p t :=
  (mass_sum.mul_right _).of_norm_bounded (step_bound hw t)
lemma step_meas (w : Nat.Primes → ℝ) (p : Nat.Primes) : Measurable (step w p) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const
lemma regS (hw : Weights w) : Reg 2 (S w) := by
  refine ⟨by norm_num,?_,(∑' p, mass p)*6,mul_nonneg (tsum_nonneg (fun p => (Real.exp_pos _).le)) (by norm_num),fun t => ?_⟩
  · exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset Nat.Primes))
      (f := fun s t => ∑ p ∈ s, step w p t)
      (fun s => Finset.measurable_sum _ (fun p _ => step_meas w p))
      (tendsto_pi_nhds.mpr fun t => (step_sum hw t).hasSum)
  · rw [mul_assoc,← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (step_sum hw t).norm).trans
      ((step_sum hw t).norm.tsum_le_tsum (step_bound hw t) (mass_sum.mul_right _))
lemma window (hw : Weights w) (hc : 0<c) :
    E w c = (move c (S w) - S w) - fun _ => c := by
  funext t
  simp only [E,Pi.sub_apply,move,S,← (step_sum hw (t+c)).tsum_sub (step_sum hw t)]
  congr 1
  apply tsum_congr
  intro p
  unfold step L
  split_ifs <;> grind
lemma regC (c : ℝ) : Reg 2 (fun _ => c) := by
  exact ⟨by norm_num,measurable_const,‖c‖,norm_nonneg _,fun t =>
    le_mul_of_one_le_right (norm_nonneg c) (Real.one_le_exp_iff.mpr (by positivity))⟩
lemma regE (hw : Weights w) (hc : 0<c) : Reg 2 (E w c) := by
  rw [window hw hc]
  exact (((regS hw).shift c).sub (regS hw)).sub (regC c)
lemma window_G (hw : Weights w) (hc : 0<c) (Q : ℝ) :
    G w c Q = move Q (prim (E w c)) - prim (E w c) := by
  funext t
  simp only [G,Pi.sub_apply,move,prim,intervalIntegral.integral_comp_add_left,add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((regE hw hc).int 0 t) ((regE hw hc).int t (t+Q)),add_sub_cancel_left]
lemma regG (hw : Weights w) (hc : 0<c) (Q : ℝ) : Reg 3 (G w c Q) := by
  rw [window_G hw hc]
  have h := (regE hw hc).primitive
  norm_num at h
  exact (h.shift Q).sub h

variable {z : ℂ}
def K (V : ℝ → ℝ) (z : ℂ) (t : ℝ) := (V t:ℂ)*Complex.exp (-(z*t))
lemma lap (V : ℝ → ℝ) (z : ℂ) : laplace V z = ∫ t in Ioi 0, K V z t :=
  integral_Ici_eq_integral_Ioi
lemma kn (V : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    ‖K V z t‖ = ‖V t‖*Real.exp (-z.re*t) := by
  simp [K,Complex.norm_exp]
lemma Reg.ki (h : Reg d V) (hz : d < z.re) : IntegrableOn (K V z) (Ioi 0) := by
  obtain ⟨M,hm,b⟩ := h.bound
  have m := h.meas
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).const_mul M).mono'
    (show Measurable (K V z) by unfold K; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have e := b t
  rw [abs_of_pos (show 0<t from ht)] at e
  rw [kn,sub_eq_add_neg,add_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
lemma lapsub (hv : Reg d V) (hw : Reg d W) (hz : d < z.re) :
    laplace (V-W) z=laplace V z-laplace W z := by
  rw [lap,lap,lap,← integral_sub (hv.ki hz) (hw.ki hz)]
  simp [K,sub_mul]
lemma tail (a : ℝ) (hz : 0 < z.re) :
    (∫ t in Ioi a, Complex.exp (-(z*t))) = Complex.exp (-(z*a))/z := by
  simpa using integral_exp_mul_complex_Ioi (a := -z) (by simpa) a
lemma lp (p : Nat.Primes) : 0 ≤ L p :=
  Real.log_nonneg (by exact_mod_cast p.property.one_le)
lemma ks (w : Nat.Primes → ℝ) (z : ℂ) (p : Nat.Primes) :
    K (step w p) z = (Ioi (L p)).indicator (fun t => (w p:ℂ)*Complex.exp (-(z*t))) := by
  funext t
  by_cases ht : L p < t <;> simp [K,step,Set.indicator,ht]
lemma ls (hw : Weights w) (hz : 2 < z.re) :
    laplace (S w) z=(∑' p, (w p:ℂ)*Complex.exp (-(z*L p)))/z := by
  have hp : 0<z.re := by linarith
  have hi (p : Nat.Primes) : IntegrableOn (K (step w p) z) (Ioi 0) := by
    rw [ks]
    apply Integrable.indicator _ measurableSet_Ioi
    simpa using (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).const_mul (w p:ℂ)
  have hsum : Summable fun p => ∫ t in Ioi 0, ‖K (step w p) z t‖ := by
    apply (mass_sum.mul_right (6/z.re)).of_nonneg_of_le
    · exact fun p => integral_nonneg fun t => norm_nonneg _
    intro p
    have eq : (fun t => ‖K (step w p) z t‖) =
        (Ioi (L p)).indicator (fun t => ‖w p‖*Real.exp (-z.re*t)) := by
      funext t
      rw [kn]
      by_cases h : L p < t <;> simp [step,indicator,h]
    rw [eq,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (lp p)),
      integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hp),neg_div_neg_eq,← mul_div_assoc,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [mul_comm (mass p)]
    exact mul_le_mul (hw.unit p) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hz.le) (lp p))) (Real.exp_pos _).le (by norm_num)
  rw [lap,show K (S w) z = fun t => ∑' p, K (step w p) z t by
    funext t; simp only [K,S,Complex.ofReal_tsum,tsum_mul_right],
    ← integral_tsum_of_summable_integral_norm hi hsum,← tsum_div_const]
  apply tsum_congr
  intro p
  rw [ks,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (lp p)),
    integral_const_mul,tail _ hp,mul_div_assoc]
def cut (a : ℝ) (V : ℝ → ℝ) (z : ℂ) := ∫ t in Ioc 0 a, K V z t
lemma moved (hv : Reg d V) (ha : 0 ≤ c) (hz : d < z.re) :
    laplace (move c V) z = Complex.exp (c*z)*(laplace V z-cut c V z) := by
  have hs : Ioi c ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi ha
  have eq : Ioi (0:ℝ) = Ioc 0 c ∪ Ioi c := by ext x; simp; grind
  rw [lap,lap,eq,setIntegral_union (by rw [Set.disjoint_left]; intro x h k; exact (not_lt.mpr h.2) k)
    measurableSet_Ioi ((hv.ki hz).mono_set Ioc_subset_Ioi_self) ((hv.ki hz).mono_set hs)]
  unfold cut
  rw [add_sub_cancel_left,← eq,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi c).indicator (K V z)) c,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · simp [indicator,ht,K,move,← mul_assoc]
    rw [mul_assoc (Complex.exp _),mul_left_comm,← Complex.exp_add]
    ring_nf
  · simp [indicator,ht]

lemma entire_cut (hv : Reg d V) (a : ℝ) : Differentiable ℂ (cut a V) := by
  intro x
  let J := fun z : ℂ => fun t : ℝ => Complex.exp (-(z*t))*(-(t:ℂ))
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=a))).exists_bound_of_continuousOn
    (f := fun p : ℂ × ℝ => J p.1 p.2) (by unfold J; fun_prop)
  have iv : IntegrableOn V (Ioc 0 a) := (hv.loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have m := hv.meas
  have ik : IntegrableOn (K V x) (Ioc 0 a) := by
    have h : Continuous (fun t : ℝ => Complex.exp (-(x*t))) := by fun_prop
    exact ((hv.loc.integrableOn_isCompact isCompact_Icc).ofReal.mul_continuousOn h.continuousOn
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=K V) (F':=fun z t => (V t:ℂ)*J z t) (bound:=fun t => ‖V t‖*M)
    (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)) ?_ ik ?_ ?_ (iv.norm.mul_const M) ?_).2.differentiableAt
  · exact Eventually.of_forall fun z => (show Measurable (K V z) by unfold K; fun_prop).aestronglyMeasurable
  · exact (show Measurable (fun t => (V t:ℂ)*J x t) by unfold J; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM (z,t) ⟨hz,Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  · filter_upwards with t z hz
    simpa [K,J] using (((hasDerivAt_id' z).mul_const (t:ℂ)).neg.cexp.const_mul (V t:ℂ))
def correction (a : ℝ) (V : ℝ → ℝ) (z : ℂ) := -Complex.exp (a*z)*cut a V z
lemma corr (hv : Reg d V) (a : ℝ) : AnalyticOnNhd ℂ (correction a V) univ := by
  have h : Differentiable ℂ (correction a V) :=
    (((differentiable_const (a:ℂ)).mul differentiable_id).cexp.neg).mul (entire_cut hv a)
  exact fun z _ => h.analyticAt z
theorem regular_E (hw : Weights w) (hc : 0<c) :
    LocallyIntegrableOn (E w c) (Ici 0) volume ∧ E w c =O[atTop] fun t => Real.exp (3*t) :=
  ⟨(regE hw hc).loc.locallyIntegrableOn _,(regE hw hc).growth (by norm_num)⟩
theorem regular_G (hw : Weights w) (hc : 0<c) (_hQ : 0<Q) :
    LocallyIntegrableOn (G w c Q) (Ici 0) volume ∧ G w c Q =O[atTop] fun t => Real.exp (3*t) :=
  ⟨(regG hw hc Q).loc.locallyIntegrableOn _,(regG hw hc Q).growth le_rfl⟩
theorem transform_E (hw : Weights w) (hc : 0<c) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ z : ℂ, 3 < z.re →
      laplace (E w c) z = ((Complex.exp (c*z)-1)/z)*
        (∑' p : Nat.Primes, (w p:ℂ)*Complex.exp (-(z*Real.log (p.val:ℝ)))) - c/z + F z := by
  refine ⟨_,corr (regS hw) c,fun z hz => ?_⟩
  have h : 2 < z.re := by linarith
  have lc : laplace (fun _ => c) z = c/z := by
    rw [lap]
    unfold K
    rw [integral_const_mul,tail _ (by linarith : 0<z.re)]
    simp [div_eq_mul_inv]
  have s := regS hw
  rw [window hw hc,lapsub ((s.shift c).sub s) (regC c) h,lapsub (s.shift c) s h,moved s hc.le h,ls hw h,lc]
  unfold L correction
  ring
#print axioms regular_E
#print axioms regular_G
#print axioms transform_E

lemma primitive_lap (hv : Reg d V) (hz : d < z.re) :
    laplace (prim V) z = laplace V z / z := by
  have hp := lt_of_le_of_lt hv.hd hz
  let μ := volume.restrict (Ioi (0:ℝ))
  let f := fun u t : ℝ => (Ioi u).indicator (fun x : ℝ => (V u:ℂ)*Complex.exp (-(z*x))) t
  have hm : Measurable (Function.uncurry f) := by
    have m := hv.meas
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (show Measurable (fun p : ℝ × ℝ => (V p.1:ℂ)*Complex.exp (-(z*p.2))) by fun_prop) measurable_const
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun u => ?_
      apply Integrable.indicator _ measurableSet_Ioi
      simpa [μ] using (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).const_mul (V u:ℂ)
    · refine ((hv.ki hz).norm.div_const z.re).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change ‖K V z u‖/z.re = ∫ t in Ioi 0, ‖f u t‖
      have he : (fun t => ‖f u t‖) = (Ioi u).indicator (fun t => ‖V u‖ * Real.exp (-z.re*t)) := by
        funext t
        by_cases h : u<t <;> simp [f,indicator,h,Complex.norm_exp]
      rw [he,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hu)),
        integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hp),neg_div_neg_eq,kn,mul_div_assoc]
  have he := integral_integral_swap (f:=f) hi
  calc
    _ = ∫ t, ∫ u, f u t ∂μ ∂μ := by
      rw [lap]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have e : (fun u => f u t) = (Iio t).indicator (fun u => (V u:ℂ)*Complex.exp (-(z*t))) := by
        funext u; rfl
      change K (prim V) z t = ∫ u in Ioi 0, f u t
      rw [e,setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ) ∩ Iio t = Ioo 0 t by rfl,
        ← integral_Ioc_eq_integral_Ioo,integral_mul_const]
      unfold K prim
      rw [intervalIntegral.integral_of_le (le_of_lt ht),integral_complex_ofReal]
    _ = ∫ u, ∫ t, f u t ∂μ ∂μ := he.symm
    _ = _ := by
      rw [lap,← integral_div]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change (∫ t in Ioi 0, f u t) = K V z u / z
      unfold f K
      rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hu)),
        integral_const_mul,tail _ hp,mul_div_assoc]

theorem transform_G (hw : Weights w) (hc : 0<c) (hq : 0<Q) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ z : ℂ, 3 < z.re →
      laplace (G w c Q) z = ((Complex.exp (Q*z)-1)/z)*laplace (E w c) z + F z := by
  have h := (regE hw hc).primitive
  norm_num at h
  refine ⟨_,corr h Q,fun z hz => ?_⟩
  rw [window_G hw hc,lapsub (h.shift Q) h hz,moved h hq.le hz,primitive_lap (regE hw hc) (by linarith)]
  unfold correction
  ring
#print axioms primitive_lap
#print axioms transform_G

end PrimeOrb.Box26
end

/- One-sided strip exclusion -/
noncomputable section
namespace PrimeOrb.BoxPole
open Filter Set MeasureTheory Asymptotics
open PrimeOrb.Landau PrimeOrb.Box26
open scoped Topology
set_option maxHeartbeats 1200000

/-- Normalized prime series. Only an initial right half-plane is needed
for identification, since the continuation is supplied separately. -/
structure Series (w : Nat.Primes → ℝ) (F R : ℂ → ℂ)  : Prop extends Data F R where
  size : Weights w
  sum (z : ℂ) : 3 < z.re →
    (∑' p : Nat.Primes, (w p:ℂ) * Complex.exp (-(z*Real.log (p.val:ℝ)))) = F (1+z)

def Reading (V : ℝ → ℝ) (F K : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn V (Ici 0) ∧
  (V =O[atTop] fun u => Real.exp (3*u)) ∧
  ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A univ ∧
    ∀ z : ℂ, 3 < z.re → transform F K A z = laplace V z

variable {F R K : ℂ → ℂ} {V : ℝ → ℝ} {w : Nat.Primes → ℝ} {c Q β : ℝ}

theorem Series.first (h : Series w F R) (hc : 0 < c) :
    Reading (E w c) F (H c) := by
  obtain ⟨a,ha,eq⟩ := transform_E h.size hc
  obtain ⟨li,g⟩ := regular_E h.size hc
  refine ⟨li,g,a,ha,fun z hz => ?_⟩
  have ne : z ≠ 0 := by rintro rfl; norm_num at hz
  rw [eq z hz, h.sum z hz, transform_eq F _ _ ne, H_eq c ne, H_zero]

/-- The second logarithmic interval changes the entire correction by
-c (H_Q(z)-Q)/z in addition to multiplying the earlier correction by H_Q. -/
theorem Series.second (h : Series w F R) (hc : 0 < c) (hq : 0 < Q) :
    Reading (G w c Q) F (fun z => H Q z * H c z) := by
  obtain ⟨_,_,a,ha,ea⟩ := h.first hc
  obtain ⟨d,hd,ed⟩ := transform_G h.size hc hq
  obtain ⟨li,g⟩ := regular_G h.size hc hq
  refine ⟨li,g,fun z => H Q z * a z + d z - c * dslope (H Q) 0 z, ?_, fun z hz => ?_⟩
  · intro z h'
    exact (((H_analytic Q z).mul (ha z h')).add (hd z h')).sub
      (analyticAt_const.mul ((H_analytic Q z).dslope 0))
  · have ne : z ≠ 0 := by rintro rfl; norm_num at hz
    rw [ed z hz, ← ea z hz, ← H_eq Q ne, transform_eq F _ _ ne,transform_eq F _ _ ne,
      dslope_of_ne _ ne,slope_def_field, H_zero,H_zero,sub_zero]
    ring

def Positive (V : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ σ : ℝ, β-1 < σ →
    IntegrableOn (fun u : ℝ => Real.exp (-σ*u)*max (V u) 0) (Ici 0)

theorem Reading.exclude (v : Reading V F K) (h : Data F R) (k : Multiplier K)
    (hb : 1/2 ≤ β) (hp : Positive V β) :
    ∀ s : ℂ, β < s.re → s.re < 1 → R s = 0 := by
  obtain ⟨li,g,a,ha,eq⟩ := v
  have mm : MeromorphicOn (transform F K a) {z | β-1 < z.re} :=
    fun z hz => (h.transform_simple k ha (z := z)
      (by change β-1 < z.re at hz; linarith)).mer
  obtain ⟨_,_,reg,_,_⟩ := positive_both li g mm eq
    (fun x hx => h.real_pole k ha x (by linarith)) hp
  intro s hs hu
  have h1 : β-1 < (s-1).re := by simpa using hs
  have h2 : (s-1).re < 0 := by simpa using hu
  simpa using (h.strip_iff k ha (by linarith : -(1/2) < (s-1).re) h2).mp (reg _ h1)

theorem positive_of_upper (li : LocallyIntegrableOn V (Ici 0))
    {C : ℝ} (h : ∀ᶠ t : ℝ in atTop, V t ≤ C * Real.exp ((β-1)*t)) :
    Positive V β := by
  have pos : LocallyIntegrableOn (fun u => max (V u) 0) (Ici 0) := by
    intro x hx
    obtain ⟨s,hs,int⟩ := li x hx
    exact ⟨s,hs,Integrable.pos_part int⟩
  have hg : (fun u => max (V u) 0) =O[atTop] (fun t => Real.exp ((β-1)*t)) := by
    refine isBigO_iff.mpr ⟨|C|,?_⟩
    filter_upwards [h] with t ht
    rw [Real.norm_of_nonneg (le_max_right ..),Real.norm_of_nonneg (Real.exp_pos _).le]
    exact max_le (ht.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  exact fun _ hs => integrableOn_exp_neg_mul_of_isBigO_exp pos hg hs

/-- The dyadic alternative of Theorem 26.2, for every positive integral
moment. There is no dilation scale or upper bound on c in this statement. -/
theorem Series.dyadic (h : Series w F R) (hc : 0 < c) (hb : 1/2 ≤ β)
    {j : ℕ} (hj : 1 ≤ j) {C k : ℝ}
    (blocks : ∀ᶠ Z : ℝ in atTop,
      IntegrableOn (fun x => (max (E w c (Real.log x)) 0)^j / x) (Ioc Z (2*Z)) ∧
      (∫ x in Ioc Z (2*Z), (max (E w c (Real.log x)) 0)^j / x) ≤
        C * Z^(-(j:ℝ)*(1-β)) * (Real.log Z)^k) :
    ∀ s : ℂ, β < s.re → s.re < 1 → R s = 0 :=
  (h.first hc).exclude h.toData (interval hc) hb
    (Block31.dyadic (h.first hc).1 hj blocks)

/-- The two-interval obstruction with the full-ray upper bound. -/
theorem Series.upper (h : Series w F R) (hc : 0 < c) (hq : 0 < Q)
    (hb : 1/2 ≤ β) {C : ℝ}
    (bound : ∀ᶠ t : ℝ in atTop, G w c Q t ≤ C * Real.exp ((β-1)*t)) :
    ∀ s : ℂ, β < s.re → s.re < 1 → R s = 0 :=
  (h.second hc hq).exclude h.toData ((interval hq).product (interval hc)) hb
    (positive_of_upper (h.second hc hq).1 bound)

end PrimeOrb.BoxPole
end
#print axioms PrimeOrb.BoxPole.Series.first
#print axioms PrimeOrb.BoxPole.Series.second
#print axioms PrimeOrb.BoxPole.Reading.exclude
#print axioms PrimeOrb.BoxPole.positive_of_upper
#print axioms PrimeOrb.BoxPole.Series.dyadic
#print axioms PrimeOrb.BoxPole.Series.upper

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

/- The closed left edge -/
noncomputable section
namespace PrimeOrb.BoxPole
open Filter Set MeasureTheory Asymptotics PrimeOrb.Landau PrimeOrb.Boundary PrimeOrb.Box26
open scoped Topology
set_option maxHeartbeats 1000000

variable {F R K : ℂ → ℂ} {V : ℝ → ℝ} {w : Nat.Primes → ℝ} {c Q β : ℝ}

/-- The boundary costs only a one-sided Abel mean, with the real
residue sign imposed at the boundary as well as in the open strip. -/
theorem Reading.closed_of_mean (v : Reading V F K) (h : Data F R) (k : Multiplier K)
    (hb : 1/2 < β) (hu : β < 1) (hp : Positive V β)
    (hm : Tendsto (fun u => u * positiveMass V (β-1+u)) (𝓝[>] 0) (𝓝 0)) :
    ∀ s : ℂ, β ≤ s.re → s.re < 1 → R s = 0 := by
  have interior := v.exclude h k hb.le hp
  obtain ⟨li,g,a,ha,eq⟩ := v
  have mm : MeromorphicOn (transform F K a) {z | β-1 < z.re} :=
    fun z hz => (h.transform_simple k ha (z := z)
      (by change β-1 < z.re at hz; linarith)).mer
  obtain ⟨pos,neg,_,an,ag⟩ := positive_both li g mm eq
    (fun x hx => h.real_pole k ha x (by linarith)) hp
  have bn : β-1 < 0 := by linarith
  have ar := h.transform_simple k ha (z := ((β-1:ℝ):ℂ)) (show -(1/2) < β-1 by linarith)
  have sign : 0 ≤ (K (↑(β-1:ℝ))*coeff R (↑(β-1:ℝ))).re := by
    obtain ⟨x,hx,ex⟩ := k.pos (β-1) bn
    obtain ⟨y,hy,ey⟩ := h.sign β hb hu
    have id : (1:ℂ)+(↑(β-1:ℝ)) = (β:ℂ) := by push_cast; ring
    rw [coeff,ite_eq_right (Complex.ofReal_ne_zero.mpr bn.ne),id,ex,ey,← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg hx.le hy
  intro s hs hi
  rcases hs.eq_or_lt with e|lt
  · have line : (s-1).re = β-1 := by simp [e]
    have S := h.transform_simple k ha (z:=s-1) (by rw [line]; linarith)
    have van := abel li.aestronglyMeasurable.aemeasurable pos neg an ag hm ar sign line S
    simpa only [coeff,ite_eq_right (show s-1 ≠ 0 from sub_ne_zero.mpr
      (by rintro rfl; simp at hi)),add_sub_cancel] using
      (mul_eq_zero.mp van).resolve_left (k.ne _ (by rw [line]; exact bn))
  · exact interior s lt hi

theorem Reading.closed (v : Reading V F K) (h : Data F R) (k : Multiplier K)
    (hb : 1/2 < β) (hu : β < 1)
    (small : Tendsto (fun t => Real.exp (-(β-1)*t)*max (V t) 0) atTop (𝓝 0)) :
    ∀ s : ℂ, β ≤ s.re → s.re < 1 → R s = 0 := by
  have hp : Positive V β := by
    apply positive_of_upper (C:=1) v.1
    filter_upwards [small.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))] with t ht
    rw [neg_mul, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at ht
    simpa using (le_max_left _ _).trans ht.le
  exact v.closed_of_mean h k hb hu hp (mean_zero v.1 hp small)

/-- Forward boundary assertion for the untrimmed two-interval reading. -/
theorem Series.small (h : Series w F R) (hc : 0 < c) (hq : 0 < Q)
    (hb : 1/2 < β) (hu : β < 1)
    (little : Tendsto (fun t => Real.exp (-(β-1)*t)*max (G w c Q t) 0) atTop (𝓝 0)) :
    ∀ s : ℂ, β ≤ s.re → s.re < 1 → R s = 0 :=
  (h.second hc hq).closed h.toData ((interval hq).product (interval hc)) hb hu little

end PrimeOrb.BoxPole
end
#print axioms PrimeOrb.BoxPole.Reading.closed_of_mean
#print axioms PrimeOrb.BoxPole.Reading.closed
#print axioms PrimeOrb.BoxPole.Series.small

/- Position of the first interval -/
noncomputable section
open Filter
open scoped Topology
namespace PrimeOrb.Placement
def lam (J c : ℝ) := 2*J+98+c^2*J
def beta (J c : ℝ) := 1-(J-1)/lam J c
def R (Q : ℝ) (n : ℕ) := (n:ℝ)*Q
def N (J c Q : ℝ) (n : ℕ) := ⌈c*J*R Q n⌉₊
def valid (J c Q : ℝ) (n : ℕ) (r : ℝ) :=
  1 ≤ N J c Q n ∧ -R Q n+c ≤ r ∧ r ≤ R Q n-((N J c Q n:ℝ)-1)*c
def pos (J Q : ℝ) (n : ℕ) (r : ℝ) := (2*J+99)*R Q n-r
variable {J c Q : ℝ} {G : ℝ → ℝ} {m : ℕ → ℝ → ℝ} {D C : ℝ}

theorem log_position (n : ℕ) (r : ℝ) :
    Real.log ((Real.exp (J*R Q n))^2 * (Real.exp (R Q n))^100) - r - R Q n =
      pos J Q n r := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  unfold pos
  push_cast
  ring

theorem span (n : ℕ) (t : ℝ) :
    (∃ r, valid J c Q n r ∧ t=pos J Q n r) ↔
      1 ≤ N J c Q n ∧ (2*J+98)*R Q n + ((N J c Q n:ℝ)-1)*c ≤ t ∧
      t ≤ (2*J+100)*R Q n-c := by
  unfold valid pos
  constructor
  · rintro ⟨r,⟨h,h₁,h₂⟩,rfl⟩
    exact ⟨h,by linarith,by linarith⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨(2*J+99)*R Q n-t,⟨h,by linarith,by linarith⟩,by ring⟩

theorem cover (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2) (n₀ : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, n₀ ≤ n ∧ ∃ r, valid J c Q n r ∧ t=pos J Q n r ∧
      lam J c*R Q n ≤ t ∧ t < lam J c*R Q n + lam J c*Q := by
  have hj : 0<J := by linarith
  have hl : 0<lam J c := by unfold lam; positivity
  have hd : 0<(2-c^2*J)*Q := mul_pos (by linarith) hQ
  let k := max (n₀+1) ⌈(lam J c*Q+c)/((2-c^2*J)*Q)⌉₊
  filter_upwards [eventually_ge_atTop ((k:ℝ)*(lam J c*Q))] with t ht
  let n := ⌊t/(lam J c*Q)⌋₊
  have kn : k ≤ n := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ht)
  have hn : n₀+1 ≤ n := (le_max_left _ _).trans kn
  have hnp : 0<n := by omega
  have hr : 0<R Q n := by unfold R; positivity
  have hp := mul_pos (mul_pos hc hj) hr
  have hN : 1 ≤ N J c Q n := Nat.ceil_pos.mpr hp
  have hceil : (N J c Q n:ℝ) < c*J*R Q n+1 := Nat.ceil_lt_add_one hp.le
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 : lam J c*R Q n ≤ t := by
    have e : (n:ℝ) ≤ t/(lam J c*Q) := Nat.floor_le (by positivity)
    unfold R
    linarith [(le_div_iff₀ (by positivity)).mp e]
  have h2 : t < lam J c*R Q n+lam J c*Q := by
    have e : t < ((n:ℝ)+1)*(lam J c*Q) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    unfold R
    linarith
  have e : (lam J c*Q+c)/((2-c^2*J)*Q) ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans kn))
  have gap := (div_le_iff₀ hd).mp e
  have h3 : t ≤ (2*J+100)*R Q n-c := by
    unfold lam at gap h2
    unfold R at h2 ⊢
    linarith
  have h4 : (2*J+98)*R Q n+((N J c Q n:ℝ)-1)*c ≤ t := by
    unfold lam at h1
    linarith [mul_lt_mul_of_pos_right hceil hc]
  obtain ⟨r,hv,he⟩ := (span (J:=J) (c:=c) (Q:=Q) n t).mpr ⟨hN,h4,h3⟩
  exact ⟨n,by omega,r,hv,he,h1,h2⟩

#print axioms log_position
#print axioms span
#print axioms cover

lemma negligible (hJ : 100000 ≤ J) (hQ : 0<Q) (D : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, D*Real.exp ((1-100*J)*R Q n) ≤ δ*Real.exp ((1-J)*R Q n) := by
  have hj : 0<J := by linarith
  have hp : 0<δ*99*J*Q := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (D/(δ*99*J*Q))
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh := (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr hn))
  have h1 : D ≤ δ*Real.exp (99*J*R Q n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hd.le)
    unfold R
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((1-100*J)*R Q n)).le
  rw [mul_assoc,← Real.exp_add,show 99*J*R Q n+(1-100*J)*R Q n=(1-J)*R Q n by ring] at h2
  exact h2

lemma lift_bound (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2)
    (herr : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G (pos J Q n r) - m n r ≤ D*Real.exp ((1-100*J)*R Q n))
    {δ : ℝ} (hd : 0<δ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r → m n r ≤ δ*Real.exp ((1-J)*R Q n)) :
    ∀ᶠ t : ℝ in atTop, max (G t) 0 ≤
      (2*δ*Real.exp ((J-1)*Q))*Real.exp ((beta J c-1)*t) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((herr.and hm).and (negligible hJ hQ D hd))
  filter_upwards [cover hJ hc hQ hρ k] with t ht
  obtain ⟨n,hn,r,hv,he,_,hi⟩ := ht
  obtain ⟨⟨ha,hb⟩,hd'⟩ := hk n hn
  have h0 : G t ≤ 2*δ*Real.exp ((1-J)*R Q n) := by
    rw [he]
    linarith [ha r hv,hb r hv]
  have hj : 0<J := by linarith
  have hl : 0<lam J c := by unfold lam; positivity
  have hs : (1-J)*R Q n ≤ (J-1)*Q + (beta J c-1)*t := by
    unfold beta
    have h1 := mul_le_mul_of_nonneg_left hi.le (show 0≤J-1 by linarith)
    field_simp
    linarith
  refine max_le (h0.trans ?_) (by positivity)
  rw [mul_assoc (2*δ),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)

theorem transfer (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2)
    (herr : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G (pos J Q n r) - m n r ≤ D*Real.exp ((1-100*J)*R Q n))
    (hm : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r → m n r ≤ C*Real.exp ((1-J)*R Q n)) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in atTop, G t ≤ K*Real.exp ((beta J c-1)*t) := by
  have hd : 0 < |C| + 1 := by positivity
  have hg := lift_bound hJ hc hQ hρ herr hd (hm.mono fun n h r hr =>
    (h r hr).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le))
  exact ⟨_,hg.mono fun t ht => (le_max_left _ _).trans ht⟩

theorem small (hJ : 100000 ≤ J) (hc : 0<c) (hQ : 0<Q) (hρ : c^2*J<2)
    (herr : ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G (pos J Q n r) - m n r ≤ D*Real.exp ((1-100*J)*R Q n))
    (hm : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      max (m n r) 0 ≤ ε*Real.exp ((1-J)*R Q n)) :
    Tendsto (fun t => Real.exp (-(beta J c-1)*t)*max (G t) 0) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(4*Real.exp ((J-1)*Q))
  have hd : 0<δ := by unfold δ; positivity
  have hg := lift_bound hJ hc hQ hρ herr hd ((hm δ hd).mono fun n h r hr =>
    (le_max_left _ _).trans (h r hr))
  filter_upwards [hg] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) ?_
  rw [neg_mul,Real.exp_neg]
  unfold δ
  field_simp
  linarith
#print axioms negligible
#print axioms lift_bound
#print axioms transfer
#print axioms small

end PrimeOrb.Placement

end

/- The limiting strip -/
noncomputable section
open Filter
open scoped Topology
namespace PrimeOrb.Placement


variable {J c : ℝ}
theorem beta_range (hJ : 100000 ≤ J) (_hc : 0 ≤ c) :
    1/2 < beta J c ∧ beta J c < 1 := by
  have hj : 0<J := by linarith
  have hl : 0<lam J c := by unfold lam; positivity
  unfold beta
  constructor
  · field_simp
    unfold lam
    linarith [mul_nonneg (sq_nonneg c) hj.le]
  · exact sub_lt_self _ (div_pos (by linarith) hl)

theorem beta_zero (hJ : 100000 ≤ J) :
    beta J 0 = 1/2+50/(2*J+98) := by
  have hp : 0<2*J+98 := by linarith
  simp only [beta,lam,zero_pow (by decide : 2≠0),zero_mul,add_zero]
  field_simp
  ring

theorem beta_strict (hJ : 100000 ≤ J) (hc : 0<c) :
    beta J 0 < beta J c := by
  have hj : 0<J := by linarith
  have hl : 0<lam J 0 := by unfold lam; positivity
  have h : lam J 0 < lam J c := by
    simp only [lam,zero_pow (by decide : 2≠0),zero_mul,add_zero]
    exact lt_add_of_pos_right _ (by positivity)
  unfold beta
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by linarith) hl h) _

theorem beta_limit (hJ : 100000 ≤ J) :
    Tendsto (beta J) (𝓝[>] 0) (𝓝 (beta J 0)) := by
  have hl : 0<lam J 0 := by simp [lam]; linarith
  have ha : ContinuousAt (lam J) 0 := by unfold lam; fun_prop
  have hb : ContinuousAt (beta J) 0 :=
    continuousAt_const.sub (continuousAt_const.div ha hl.ne')
  exact hb.continuousWithinAt

theorem choose_width (hJ : 100000 ≤ J) {x : ℝ} (hx : beta J 0 < x) :
    ∃ c : ℝ, 0<c ∧ c^2*J<2 ∧ beta J c<x := by
  have h : ContinuousWithinAt (fun c : ℝ => c^2*J) (Set.Ioi 0) 0 := by fun_prop
  have h1 : ∀ᶠ c in 𝓝[>] (0:ℝ), c^2*J<2 :=
    h.tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2*J<2))
  have hp : ∀ᶠ c in 𝓝[>] (0:ℝ), 0<c := self_mem_nhdsWithin
  exact (hp.and (h1.and ((beta_limit hJ).eventually (gt_mem_nhds hx)))).exists

theorem open_strip_iff (hJ : 100000 ≤ J) (R : ℂ → ℂ) :
    (∀ c : ℝ, 0<c → c^2*J<2 → ∀ s : ℂ, beta J c < s.re → s.re < 1 → R s=0) ↔
    (∀ s : ℂ, beta J 0 < s.re → s.re < 1 → R s=0) := by
  constructor
  · intro h s hs hu
    obtain ⟨c,hc,hw,ht⟩ := choose_width hJ hs
    exact h c hc hw s ht hu
  · intro h c hc _ s hs hu
    exact h s ((beta_strict hJ hc).trans hs) hu

theorem closed_strip_iff (hJ : 100000 ≤ J) (R : ℂ → ℂ) :
    (∀ c : ℝ, 0<c → c^2*J<2 → ∀ s : ℂ, beta J c ≤ s.re → s.re < 1 → R s=0) ↔
    (∀ s : ℂ, beta J 0 < s.re → s.re < 1 → R s=0) := by
  constructor
  · intro h
    exact (open_strip_iff hJ R).mp (fun c hc hw s hs => h c hc hw s hs.le)
  · intro h c hc _ s hs hu
    exact h s ((beta_strict hJ hc).trans_le hs) hu

#print axioms beta_range
#print axioms beta_zero
#print axioms beta_strict
#print axioms beta_limit
#print axioms choose_width
#print axioms open_strip_iff
#print axioms closed_strip_iff

end PrimeOrb.Placement

end

/- Trimming the endpoints -/
noncomputable section
namespace PrimeOrb.Trimming
open MeasureTheory Filter Real PrimeOrb.Box26
open scoped Topology
set_option maxHeartbeats 1000000
variable {J c Q : ℝ} {w : Nat.Primes → ℝ}

/-- The finite-set form of Chebyshev's inequality used also in
OrbCofactor30.cheb. -/
lemma theta {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ S, Real.log p ≤ Real.log 4 * x := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hx)
  unfold Chebyshev.theta
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
  · obtain ⟨h,h'⟩ := hS p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h.pos,Nat.le_floor h'⟩,h⟩
  · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)

def bound (c : ℝ) := c + 6 * exp c * log 4

theorem uniform (hw : Weights w) (hc : 0 < c) (t : ℝ) :
    ‖E w c t‖ ≤ bound c := by
  classical
  let P : Nat.Primes → Prop := fun p =>
    t ≤ log (p.val:ℝ) ∧ log (p.val:ℝ) < t+c
  let f : Nat.Primes → ℝ := fun p => if P p then w p else 0
  have fn : 0 ≤ f := fun p => by
    change 0 ≤ if P p then w p else 0
    split
    · exact (hw p).1
    · exact le_rfl
  have h : (∑' p, f p) ≤ 6 * exp c * log 4 := by
    apply Real.tsum_le_of_sum_le fn
    intro S
    let T := S.filter P
    have tt : (∑ p ∈ T, log (p.val:ℝ)) ≤ log 4 * exp (t+c) := by
      have th : ∀ n ∈ T.image (fun p => p.val), Nat.Prime n ∧ (n:ℝ) ≤ exp (t+c) := by
        intro n hn
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
        have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
        exact ⟨p.property,((Real.log_lt_iff_lt_exp pp).mp (Finset.mem_filter.mp hp).2.2).le⟩
      have h' := theta (exp_pos _).le th
      rw [Finset.sum_image (show Set.InjOn (fun p : Nat.Primes => p.val) T from fun _ _ _ _ h => Subtype.ext h)] at h'
      exact h'
    change (∑ p ∈ S, if P p then w p else 0) ≤ _
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ p ∈ T, (6/exp t) * log (p.val:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
        have hl : exp t ≤ (p.val:ℝ) := (Real.le_log_iff_exp_le pp).mp (Finset.mem_filter.mp hp).2.1
        refine (hw p).2.trans ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
          (log_nonneg (by exact_mod_cast p.property.one_lt.le))) (exp_pos _) hl
      _ ≤ (6/exp t) * (log 4 * exp (t+c)) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left tt (by positivity)
      _ = 6 * exp c * log 4 := by
        rw [Real.exp_add]
        field_simp
  have e : E w c t = (∑' p, f p) - c := by
    unfold E f P
    congr 1
  have nn : 0 ≤ ∑' p, f p := tsum_nonneg (fun p => fn p)
  have lc : 0 ≤ 6*exp c*log 4 := by positivity
  rw [e, Real.norm_eq_abs,abs_le,bound]
  constructor <;> linarith

/-- Write δ=b/M^100. The actual translated endpoints are
log(1+2δ) and log(q-2δ). -/
def left (δ : ℝ) := log (1+2*δ)
def right (Q δ : ℝ) := log (exp Q-2*δ)

lemma ends {δ : ℝ} (hδ : 0 ≤ δ) (h : 4*δ ≤ exp Q-1) :
    0 ≤ left δ ∧ left δ ≤ right Q δ ∧ right Q δ ≤ Q ∧
    left δ + (Q - right Q δ) ≤ 4*δ := by
  have h1 : 1 ≤ 1+2*δ := by linarith
  have h2 : 1+2*δ ≤ exp Q-2*δ := by linarith
  have a : 0 < 1+2*δ := by linarith
  have d : 0 < exp Q-2*δ := a.trans_le h2
  have hi : Q-log (exp Q-2*δ) ≤ 2*δ := by
    have hi := Real.log_le_sub_one_of_pos (div_pos (exp_pos Q) d)
    rw [Real.log_div (exp_pos Q).ne' d.ne',Real.log_exp] at hi
    refine hi.trans (sub_le_iff_le_add.mpr ((div_le_iff₀ d).mpr ?_))
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr (h1.trans h2))]
  exact ⟨log_nonneg h1,log_le_log a h2,(log_le_iff_le_exp d).mpr (by linarith),by
    unfold left right
    linarith [Real.log_le_sub_one_of_pos a]⟩

def core (w : Nat.Primes → ℝ) (c Q δ t : ℝ) :=
  ∫ v in left δ..right Q δ, E w c (t+v)

theorem trim (hw : Weights w) (hc : 0 < c) (t : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : 4*δ ≤ exp Q - 1) :
    |G w c Q t - core w c Q δ t| ≤ 4*bound c*δ := by
  obtain ⟨lo,_,hi,cost⟩ := ends hδ h
  let f : ℝ → ℝ := fun v => E w c (t+v)
  have i (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hh := ((regE hw hc).shift t).int a b
    unfold move at hh
    simpa only [f,add_comm t] using hh
  have total : G w c Q t - core w c Q δ t =
      (∫ v in 0..left δ, f v) + (∫ v in right Q δ..Q, f v) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (i 0 (left δ)) (i _ (right Q δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (i 0 (right Q δ)) (i _ Q)
    change (∫ v in 0..Q, f v) - (∫ v in left δ..right Q δ, f v) = _
    rw [← h2,← h1]
    ring
  have m (a b : ℝ) : |∫ v in a..b, f v| ≤ bound c * |b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => uniform hw hc (t+v))
  rw [total]
  refine (abs_add_le _ _).trans ((add_le_add (m _ _) (m _ _)).trans ?_)
  rw [sub_zero, abs_of_nonneg lo, abs_of_nonneg (sub_nonneg.mpr hi), ← mul_add]
  have bc : 0 ≤ bound c := by unfold bound; positivity
  exact (mul_le_mul_of_nonneg_left cost bc).trans_eq (by ring)

end PrimeOrb.Trimming
end
#print axioms PrimeOrb.Trimming.uniform
#print axioms PrimeOrb.Trimming.ends
#print axioms PrimeOrb.Trimming.trim

/- The prescribed first interval -/
noncomputable section
namespace PrimeOrb.Trimming
open Filter Real PrimeOrb.Box26 PrimeOrb.BoxPole PrimeOrb.Placement
open scoped Topology
set_option maxHeartbeats 1200000
variable {J c Q : ℝ} {w : Nat.Primes → ℝ} {F Z : ℂ → ℂ}

/-- The integral m in the original logarithmic coordinate v on log T.
M = exp(JR), b = exp R, q = exp Q and X₀ = M²b^100. -/
def signed (w : Nat.Primes → ℝ) (J c Q : ℝ) (n : ℕ) (r : ℝ) :=
  let b := exp (R Q n)
  let M := exp (J*R Q n)
  let X := M^2 * b^100
  ∫ v in log (1/b + 2/M^100)..log (exp Q/b - 2/M^100), E w c ((log X-r)+v)

def δ (J Q : ℝ) (n : ℕ) := exp ((1-100*J)*R Q n)

theorem ratio (J Q : ℝ) (n : ℕ) :
    δ J Q n = exp (R Q n) / exp (J*R Q n)^100 := by
  rw [δ, show (1-100*J)*R Q n = R Q n - 100*(J*R Q n) by ring,
    Real.exp_sub,← Real.exp_nat_mul]
  norm_num

theorem signed_eq (n : ℕ) (r : ℝ) (hn : 4 * δ J Q n ≤ exp Q-1) :
    signed w J c Q n r = core w c Q (δ J Q n) (pos J Q n r) := by
  have d0 : 0 < δ J Q n := exp_pos _
  have d1 : 0 < exp Q-2*δ J Q n := by linarith
  have l : log (1/exp (R Q n) + 2/exp (J*R Q n)^100) = left (δ J Q n) - R Q n := by
    rw [show 1/exp (R Q n) + 2/exp (J*R Q n)^100 =
          (1+2*δ J Q n)/exp (R Q n) by rw [ratio]; field_simp,
      Real.log_div (by positivity) (exp_pos _).ne', Real.log_exp,left]
  have u : log (exp Q/exp (R Q n) - 2/exp (J*R Q n)^100) =
      right Q (δ J Q n) - R Q n := by
    rw [show exp Q/exp (R Q n) - 2/exp (J*R Q n)^100 =
          (exp Q-2*δ J Q n)/exp (R Q n) by rw [ratio]; field_simp,
      Real.log_div d1.ne' (exp_pos _).ne',Real.log_exp,right]
  unfold signed core
  dsimp only
  rw [l,u,intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_add_left,
    ← log_position]
  congr 1 <;> ring

theorem late (hj : 100000 ≤ J) (hq : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, 4 * δ J Q n ≤ exp Q - 1 := by
  have e : 0 < exp Q-1 := sub_pos.mpr (one_lt_exp_iff.mpr hq)
  filter_upwards [negligible hj hq 4 e] with n hn
  exact hn.trans (mul_le_of_le_one_right e.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold R; positivity))))

theorem error (hw : Weights w) (hj : 100000 ≤ J) (hc : 0 < c) (hq : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      G w c Q (pos J Q n r) - signed w J c Q n r ≤
        (4*bound c)*exp ((1-100*J)*R Q n) := by
  filter_upwards [late hj hq] with n hn
  intro r _
  rw [signed_eq n r hn]
  exact (le_abs_self _).trans (trim hw hc _ (exp_pos _).le hn)

/-- One constant for all placements beyond one integer threshold. -/
def Upper (w : Nat.Primes → ℝ) (J c Q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
      signed w J c Q n r ≤ C*exp ((1-J)*R Q n)

def Little (w : Nat.Primes → ℝ) (J c Q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r, valid J c Q n r →
    max (signed w J c Q n r) 0 ≤ ε*exp ((1-J)*R Q n)

theorem forced (h : Series w F Z) (hj : 100000 ≤ J) (hc : 0 < c)
    (hq : 0 < Q) (hr : c^2*J < 2) (hm : Upper w J c Q) :
    ∀ s : ℂ, beta J c < s.re → s.re < 1 → Z s = 0 := by
  obtain ⟨_,bound'⟩ := hm
  obtain ⟨_,top⟩ := transfer hj hc hq hr (error h.size hj hc hq) bound'
  exact h.upper hc hq (beta_range hj hc.le).1.le top

theorem edge (h : Series w F Z) (hj : 100000 ≤ J) (hc : 0 < c)
    (hq : 0 < Q) (hr : c^2*J < 2) (hm : Little w J c Q) :
    ∀ s : ℂ, beta J c ≤ s.re → s.re < 1 → Z s = 0 := by
  obtain ⟨hl,hu⟩ := beta_range hj hc.le
  exact h.small hc hq hl hu (Placement.small hj hc hq hr (error h.size hj hc hq) hm)

theorem all_widths (h : Series w F Z) (hj : 100000 ≤ J) (hq : 0 < Q)
    (hm : ∀ c : ℝ, 0 < c → c^2*J < 2 → Upper w J c Q) :
    ∀ s : ℂ, 1/2+50/(2*J+98) < s.re → s.re < 1 → Z s = 0 := by
  rw [← beta_zero hj]
  exact (open_strip_iff hj Z).mp (fun c hc hr => forced h hj hc hq hr (hm c hc hr))

end PrimeOrb.Trimming
end
#print axioms PrimeOrb.Trimming.ratio
#print axioms PrimeOrb.Trimming.signed_eq
#print axioms PrimeOrb.Trimming.late
#print axioms PrimeOrb.Trimming.error
#print axioms PrimeOrb.Trimming.forced
#print axioms PrimeOrb.Trimming.edge
#print axioms PrimeOrb.Trimming.all_widths
