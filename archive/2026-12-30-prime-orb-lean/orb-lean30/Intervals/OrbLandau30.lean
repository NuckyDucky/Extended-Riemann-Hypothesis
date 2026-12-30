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
