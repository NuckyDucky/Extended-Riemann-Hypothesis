import RootedChannel

/-!
# Recovering an entire field reading from samples of the squared roots

Only the convergent root and ideal series are sampled. The sample set may
depend on the field and on the candidate function. It need only accumulate
at one finite point, which may even be the boundary pole after removal.

The Dedekind continuation interface is from OpenAI math, Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.Series

open Filter Topology NumberField SuperZeta
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Rooted (twice half)

variable {s : ℂ} {K : Type} [Field K] [NumberField K] {f H : ℂ → ℂ}

/-- Use only for 1/2 < Re s < 1. The powers use Lean's complex branch. -/
def raw (s : ℂ) : ℂ :=
  (∑' j, (UnitSpectrum.squaredRoot j)^(-s)) - Reference.entireCorrection 1 s

/-- Both ideal sums in this formula are evaluated at Re (2s) > 1. -/
def sample (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (raw s / dedekindZeta ℚ (2*s)) ^ Module.finrank ℚ K *
    ((2*s-1) * dedekindZeta K (2*s))

def Fits (K : Type) [Field K] [NumberField K] (H : ℂ → ℂ) : Prop :=
  Differentiable ℂ H ∧ ∃ c : ℂ, ∃ᶠ s in 𝓝[≠] c,
    1/2 < s.re ∧ s.re < 1 ∧ H s = sample K s

theorem calibrate (hl : 1/2 < s.re) (hu : s.re < 1) :
    raw s / dedekindZeta ℚ (2*s) = Spectrum.riemannFactor s := by
  have h : 1 < (2*s).re := by rw [twice]; linarith
  rw [raw,(UnitSpectrum.root_hasSum hl hu).tsum_eq, UnitSpectrum.continuation,
    add_sub_cancel_left,dedekindZeta_rat h,mul_div_cancel_right₀ _ (riemannZeta_ne_zero_of_one_lt_re h)]

theorem rational_sample (hl : 1/2 < s.re) :
    sample ℚ s = (2*s-1)*raw s := by
  have h : 1 < (2*s).re := by rw [twice]; linarith
  rw [sample, Module.finrank_self,pow_one,dedekindZeta_rat h, mul_left_comm,
    div_mul_cancel₀ _ (riemannZeta_ne_zero_of_one_lt_re h)]

/-- A model used to prove existence and uniqueness of the requested extension. -/
def model (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ) (s : ℂ) :=
  Spectrum.riemannFactor s ^ Module.finrank ℚ K * f (2*s)

theorem entire (hf : IsContinuation K f) : Differentiable ℂ (model K f) := by
  intro u
  exact (((Multiplicity.analytic_factor u).pow _).mul
    ((hf.entire.analyticAt _).comp (Multiplicity.scale_analytic 2 u))).differentiableAt

theorem on_strip (hf : IsContinuation K f) (hl : 1/2 < s.re) (hu : s.re < 1) :
    model K f s = sample K s := by
  rw [sample,calibrate hl hu,model,hf.eqOn _ (by rw [twice]; linarith)]

theorem model_fits (hf : IsContinuation K f) : Fits K (model K f) := by
  refine ⟨entire hf,3/4,Filter.Eventually.frequently ?_⟩
  have lo : (1:ℝ)/2 < ((3:ℂ)/4).re := by norm_num
  have hi : ((3:ℂ)/4).re < 1 := by norm_num
  have hc : ContinuousAt Complex.re ((3:ℂ)/4) := Complex.continuous_re.continuousAt
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hc.eventually (lt_mem_nhds lo),hc.eventually (gt_mem_nhds hi)]
    with u hu hv using ⟨hu,hv,on_strip hf hu hv⟩

theorem identify (hf : IsContinuation K f) (h : Fits K H) : H = model K f := by
  obtain ⟨hd,c,hit⟩ := h
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := c)
    (fun u _ => hd.analyticAt u) (fun u _ => (entire hf).analyticAt u)
  exact hit.mono fun u ⟨hu,hv,he⟩ => he.trans (on_strip hf hu hv).symm

theorem unique (K : Type) [Field K] [NumberField K] : ∃! H, Fits K H := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  exact ⟨model K f,model_fits hf,fun _ h => identify hf h⟩

/-- The choice is made using only the series data and the extension condition. -/
def selected (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  Classical.choose (unique K).exists

theorem spec (K : Type) [Field K] [NumberField K] : Fits K (selected K) :=
  Classical.choose_spec (unique K).exists

theorem selected_eq (hf : IsContinuation K f) : selected K = model K f :=
  identify hf (spec K)

theorem selected_zero (hf : IsContinuation K f) (hp : 0 < s.re) :
    selected K s = 0 ↔ f (2*s) = 0 := by
  rw [selected_eq hf,model,mul_eq_zero,or_iff_right
    (pow_ne_zero _ (Spectrum.riemannFactor_ne_zero hp))]

theorem pole_value (K : Type) [Field K] [NumberField K] : selected K (1/2) ≠ 0 := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  rw [Ne,selected_zero hf (by norm_num : 0 < ((1:ℂ)/2).re), show (2:ℂ)*(1/2) = 1 by ring]
  exact hf.one_ne_zero

def restored (K : Type) [Field K] [NumberField K] (s : ℂ) :=
  selected K s / (2*s-1)

theorem restore (hf : IsContinuation K f) : restored K = Rooted.field K f := by
  funext u
  simp only [restored,selected_eq hf,model,Rooted.field,Pi.mul_apply,Pi.pow_apply,
    Function.comp_apply,meromorphicZeta,mul_div_assoc]

end FieldTarget.Series
end

#print axioms FieldTarget.Series.calibrate
#print axioms FieldTarget.Series.rational_sample
#print axioms FieldTarget.Series.entire
#print axioms FieldTarget.Series.on_strip
#print axioms FieldTarget.Series.model_fits
#print axioms FieldTarget.Series.identify
#print axioms FieldTarget.Series.unique
#print axioms FieldTarget.Series.spec
#print axioms FieldTarget.Series.selected_eq
#print axioms FieldTarget.Series.selected_zero
#print axioms FieldTarget.Series.pole_value
#print axioms FieldTarget.Series.restore
