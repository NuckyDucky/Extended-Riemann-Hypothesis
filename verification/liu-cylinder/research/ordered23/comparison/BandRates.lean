import MultiCoverage
import OrbitFrobChebotarev
import MultiGrid
import RecoveredView
/- Paired sextic analogue of the coverage step of openai/math
   Activation/High/Bridge.lean. See UPSTREAM-LICENSE.txt, Apache-2.0. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

open GreenInsideLayer HexWindow FieldTarget.PrimePairs.RelativeSelector
/-- Only the identity and the quadratic layer are needed. -/
theorem rates : Density 6 (derivedAverage K) ∧ Density 3 (extra K) := by
  have nz : Nonempty (Layer inc) := Fintype.card_pos_iff.mp (by
    rw [GreenInsideLayer.count]; decide)
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨F,hF,_⟩ := existsContinuation (discriminant23QuadraticSubfield : Type)
  obtain ⟨g,-,-,-,eq⟩ := choice
  have turn := AxisLayer.analytic inc hf hF nz
  rw [← mean23,eq,discriminant23_galois_field_finrank] at turn
  have d : Density 6 (derivedAverage K) := by
    rw [eq]
    exact fun B _ h => OrbitFrob.band_lower (by decide) turn B h
  obtain ⟨_,hi⟩ := AxisLayer.identity K
  rw [discriminant23_galois_field_finrank] at hi
  refine ⟨d,fun B r hr => ?_⟩
  have u : r/2 < B.logLength / (6:ℝ) := by norm_num at hr; linarith
  filter_upwards [OrbitFrob.band_lower (by decide) hi B (by norm_num; exact u : r/2 < B.logLength / (↑(6:ℕ) : ℝ)),
    d B (r/2) (by norm_num; exact u)] with x hx hy
  unfold extra
  simp only [Band.weight, Finset.sum_add_distrib] at hx hy ⊢
  linarith
#print axioms rates
end Orbit23
