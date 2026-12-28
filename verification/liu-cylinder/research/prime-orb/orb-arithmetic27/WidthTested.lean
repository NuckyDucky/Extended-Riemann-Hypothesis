import WidthOrdinary
import RayWide

/-! ## Uniform transfer on every covered prime band -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



open MeasureTheory

open FieldTarget.AxisInterior
open OrbArithmetic.Varying
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
theorem tested_bands (N : ℕ) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (D : ℕ) (A W : ℝ), N ≤ D ∧ 0 < D ∧ 0 < A ∧ 0 < W ∧
      ∀ᶠ T : ℝ in atTop, ∀ L : Band, L.Fundamental Q.q →
        L.carrier ⊆ Set.Icc (1/T^D) (T^D) → (L.card:ℝ) ≤ exp (30*T) →
        volume (excessSet K Q.q L T (A*T^(D*51+1)/exp (T/2))) ≤ ENNReal.ofReal W := by
  obtain ⟨D₀,B,A,W,hd₀,ha,hw,bound⟩ := ordinary_bound Q hq
  let D := max N D₀
  have nd : N ≤ D := le_max_left ..
  have d₀d : D₀ ≤ D := le_max_right ..
  have hd := hd₀.trans_le d₀d
  have hq0 : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
  refine ⟨D,A*(Q.q:ℝ)^51,W,nd,hd,by positivity,hw,?_⟩
  filter_upwards [grids Q.q_one_lt hd B] with T hT L fund sub count
  obtain ⟨G,hB⟩ := hT
  have ht := zero_lt_one.trans_le G.ht
  have inside := sub.trans (Set.Icc_subset_Icc
    (one_div_le_one_div_of_le (by positivity) G.large) G.large)
  obtain ⟨P,s,eb,em,eL⟩ := G.setup L fund inside (by exact_mod_cast count.trans G.count)
  have cap := bound s (by rwa [eb]) (by rw [eb,em]; exact (pow_le_pow_right₀ G.hm d₀d).trans G.room)
    (by rw [eL,em]; exact_mod_cast count.trans G.count)
  rw [← Measure.measure_preimage_neg volume (fullSet K s (A*log s.m))] at cap
  refine le_trans (measure_mono ?_) cap
  rintro t ⟨ht',g,hg⟩
  refine Set.mem_iUnion.mpr ⟨g,G.location eb em ht',?_⟩
  rw [em,eL]
  exact (add_le_add le_rfl (G.price ha)).trans hg

#print axioms tested_bands
end OrbArithmetic.Width.Intervals
