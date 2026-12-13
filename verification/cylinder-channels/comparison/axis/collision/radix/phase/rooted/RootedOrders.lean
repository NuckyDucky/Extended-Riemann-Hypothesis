import AxisLayer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import SuperZeta.UnitSpectrum

/-!
# Relative pole and zero orders in the Super Zeta coordinate

One factor per degree makes the normalization cancel on every relative layer.
The rational coordinate is the actual continued root sum minus its correction.
The other fields enter through their normalized Dedekind continuations.
The order and continuation interfaces use OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.Rooted

open Filter Topology NumberField SuperZeta PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis

def roots (s : ℂ) : ℂ := UnitSpectrum.continuation s - Reference.entireCorrection 1 s

def field (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ) : ℂ → ℂ :=
  Spectrum.riemannFactor ^ (Module.finrank ℚ K) * (meromorphicZeta f ∘ fun s => 2*s)

def order (u : ℂ → ℂ) (s : ℂ) : ℂ := (meromorphicOrderAt u s).untop₀

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
    {f F : ℂ → ℂ} {s : ℂ}

theorem rational_value (hf : IsContinuation ℚ f) (ha : 2*s ≠ 1) :
    field ℚ f s = roots s := by
  simp [field,roots,UnitSpectrum.continuation,hf.meromorphicZeta_eq_riemannZeta ha]

theorem root_series (hf : IsContinuation ℚ f) (h : 1/2 < s.re) (h' : s.re < 1) :
    HasSum (fun j => (UnitSpectrum.squaredRoot j)^(-s))
      (Reference.entireCorrection 1 s + field ℚ f s) := by
  have ha : 2*s ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp [two_mul] at this
    linarith
  rw [rational_value hf ha, roots, add_sub_cancel]
  exact UnitSpectrum.root_hasSum h h'

theorem order_field (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ)
    (hs : 0 < s.re) :
    meromorphicOrderAt (field K f) s = meromorphicOrderAt (meromorphicZeta f) (2*s) := by
  have hA : AnalyticAt ℂ (Spectrum.riemannFactor ^ Module.finrank ℚ K) s :=
    (Multiplicity.analytic_factor s).pow _
  rw [field, meromorphicOrderAt_mul_of_ne_zero hA
    (pow_ne_zero _ (Spectrum.riemannFactor_ne_zero hs))]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (Multiplicity.scale_analytic 2 s)
    (by rw [deriv_const_mul_id]; norm_num)

theorem order_roots (hf : IsContinuation ℚ f) (hs : 0 < s.re) :
    order roots s = orderPerDegree ℚ f (2*s) := by
  have h : roots =ᶠ[𝓝[≠] s] field ℚ f := by
    by_cases he : 2*s = 1
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (rational_value hf (show 2*u ≠ 1 by
        rw [← he]
        exact mt (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)) hu)).symm
    · have hc : ContinuousAt (fun t : ℂ => 2*t) s := by fun_prop
      filter_upwards [(hc.eventually (eventually_ne_nhds he)).filter_mono nhdsWithin_le_nhds]
        with u hu using (rational_value hf hu).symm
  rw [order, meromorphicOrderAt_congr h, order_field ℚ f hs,orderPerDegree]
  simp

theorem mero (hf : IsContinuation K f) (s : ℂ) : MeromorphicAt (field K f) s := by
  exact ((Multiplicity.analytic_factor s).meromorphicAt.pow _).mul
    ((hf.meromorphicOn (2*s) (Set.mem_univ _)).comp_analyticAt
      (Multiplicity.scale_analytic 2 s))

def quotient (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k]
    (t : ℕ) (f F : ℂ → ℂ) := field K f / (field k F) ^ t

/-- The equality here is pointwise on the positive half-plane, including
the assigned values at poles. We read orders on punctured neighborhoods. -/
theorem cancel {t : ℕ} (hd : Module.finrank ℚ k * t = Module.finrank ℚ K)
    (f F : ℂ → ℂ) (hs : 0 < s.re) :
    quotient K k t f F s = meromorphicZeta f (2*s) / meromorphicZeta F (2*s)^t := by
  simp only [quotient,field,Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,
    mul_pow, ← pow_mul, hd]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Spectrum.riemannFactor_ne_zero hs))

theorem relative_order {t : ℕ} (hd : Module.finrank ℚ k * t = Module.finrank ℚ K)
    (hf : IsContinuation K f) (hF : IsContinuation k F) (hs : 0 < s.re) :
    order (quotient K k t f F) s / (Module.finrank ℚ K : ℂ) =
      orderPerDegree K f (2*s) - orderPerDegree k F (2*s) := by
  rw [order, quotient, meromorphicOrderAt_div (mero hf s) ((mero hF s).pow _),
    meromorphicOrderAt_pow (mero hF s),order_field K f hs, order_field k F hs]
  unfold orderPerDegree
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hf.order_ne_top (2*s))
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hF.order_ne_top (2*s))
  rw [← hu,← hv]
  have hK : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hk : (Module.finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have ht : (Module.finrank ℚ k : ℂ) * t = Module.finrank ℚ K := by exact_mod_cast hd
  rw [show (t : WithTop ℤ) = ↑(t : ℤ) by simp, ← WithTop.coe_mul]
  change ((u - (t : ℤ) * v : ℤ) : ℂ) / _ = (u : ℂ) / _ - (v : ℂ) / _
  push_cast
  field_simp
  linear_combination -v * ht

end FieldTarget.Rooted
end

#print axioms FieldTarget.Rooted.rational_value
#print axioms FieldTarget.Rooted.root_series
#print axioms FieldTarget.Rooted.order_field
#print axioms FieldTarget.Rooted.order_roots
#print axioms FieldTarget.Rooted.mero
#print axioms FieldTarget.Rooted.cancel
#print axioms FieldTarget.Rooted.relative_order
