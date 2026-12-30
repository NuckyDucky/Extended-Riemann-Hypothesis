import ArcLocation

/-!
## A square-root upper bound off a set of bounded logarithmic length
For log Y = T the exceptional length is bounded independently of T,
the partition and the lift of the fundamental band. The exceptional set
may depend on T and the band, and works simultaneously for all g.
-/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open MeasureTheory Points

variable [IsGalois ℚ K]

def excessSet (K : Type) [Field K] [NumberField K] (q : ℕ) (L : Band) (T ε : ℝ) :=
  {t ∈ Set.Icc T (2*T) | ∃ g : Gal(K/ℚ),
    log q / Module.finrank ℚ K + ε ≤ L.weight (exp (-t)) (ordinary g)}

theorem bands (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (D : ℕ) (A W : ℝ), 0 < D ∧ 0 < A ∧ 0 < W ∧
      ∀ᶠ T : ℝ in atTop, ∀ L : Band, L.Fundamental Q.q →
        L.carrier ⊆ Set.Icc (1/T^D) (T^D) → (L.card:ℝ) ≤ exp (30*T) →
        volume (excessSet K Q.q L T (A*T^(D*51+1)/exp (T/2))) ≤ ENNReal.ofReal W := by
  obtain ⟨D,B,A,W,hd,ha,hw,bound⟩ := uniform Q hq
  have hq0 : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
  refine ⟨D,A*(Q.q:ℝ)^51,W,hd,by positivity,hw,?_⟩
  filter_upwards [grids Q.q_one_lt hd B] with T hT L fund sub count
  obtain ⟨G,hB⟩ := hT
  have ht := zero_lt_one.trans_le G.ht
  have inside := sub.trans (Set.Icc_subset_Icc
    (one_div_le_one_div_of_le (by positivity) G.large) G.large)
  obtain ⟨P,s,eb,em,eL⟩ := G.setup L fund inside (by exact_mod_cast count.trans G.count)
  have cap := bound s (by rwa [eb]) (by rw [eb,em]; exact G.room)
  rw [← Measure.measure_preimage_neg volume (fullSet K s (A*log s.m))] at cap
  refine le_trans (measure_mono ?_) cap
  rintro t ⟨ht',g,hg⟩
  refine Set.mem_iUnion.mpr ⟨g,G.location eb em ht',?_⟩
  rw [em,eL]
  exact (add_le_add le_rfl (G.price ha)).trans hg

#print axioms bands
end OrbArithmetic.Varying
