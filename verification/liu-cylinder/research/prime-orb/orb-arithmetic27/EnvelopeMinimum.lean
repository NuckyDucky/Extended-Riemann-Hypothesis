import EnvelopeLaw
import ArcBand

/-! ## The smallest core frequency controls the price

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Points (logs volume_logs)

theorem least (s : Scale Q.q sa) :
    ∃ ℓ, IsLeast s.core.carrier ℓ ∧
      ℓ ≤ (s.b:ℝ) / Q.q * exp (1 / (s.m:ℝ)^3) := by
  obtain ⟨ℓ,hl⟩ := s.core.isCompact.exists_isLeast (frequency s)
  have hp := s.core.pos_of_mem hl.1
  have hb := (s.regL.subset (s.regL.core_subset hl.1)).2
  have sub : logs s.core ⊆ Set.Icc (log ℓ) (log s.b) := by
    intro x hx
    exact ⟨(log_le_iff_le_exp hp).mpr (hl.2 hx),
      (le_log_iff_exp_le (hp.trans_le hb)).mpr (s.regL.subset (s.regL.core_subset hx)).2⟩
  have est : volume (logs s.core) ≤ volume (Set.Icc (log ℓ) (log s.b)) := measure_mono sub
  rw [volume_logs,Real.volume_Icc] at est
  have high := ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (log_le_log hp hb)) |>.mp est
  refine ⟨ℓ,hl,?_⟩
  have q0 : 0 < (Q.q:ℝ) := by exact_mod_cast Q.q_pos
  rw [← exp_log hp,← exp_log (hp.trans_le hb),← exp_log q0,← exp_sub,← exp_add,exp_le_exp]
  linarith only [high,s.regL.core_length]

variable {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A}
  {i : K →+* A} {J : ColdPrice (ZMod Q.q)} [IsGalois ℚ K]
  [Finite E] [Nonempty E] [NeZero n]
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable [Fintype ι] {x : ℝ}

theorem uniform (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (f : E → X)
    (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f ≤
      constant K * ((s.b:ℝ) / Q.q * exp (1 / (s.m:ℝ)^3)) * ((s.m:ℝ)^2 * (s.b:ℝ)^50) := by
  obtain ⟨ℓ,h,hb⟩ := least s
  exact (cap pf red adm h.1 f hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (constant_pos K).le) (by positivity))

#print axioms least
#print axioms uniform
end OrbArithmetic.Envelope
