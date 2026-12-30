import ArcOrdinary
import ArcVolume

/-!
## The entire fundamental band, with log p / p

The exceptional-set result is simultaneous in all Frobenius directions.
It holds on the full range b exp(-m²) ≤ x ≤ b/X.
-/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ}

def highFull (s : Scale q sa) (g : Gal(K/ℚ)) (F : ℝ) :=
  {z ∈ domain s (exp ((s.m:ℝ)^2)) |
    log q / Module.finrank ℚ K + F/s.m ≤ s.L.weight (exp z) (ordinary g)}

def fullSet (K : Type) [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams}
    (s : Scale q sa) (F : ℝ) := ⋃ g : Gal(K/ℚ), highFull s g F

omit [IsGalois ℚ K] in
lemma compare {s : Scale q sa} {g : Gal(K/ℚ)} {F G : ℝ} (h : F+2 ≤ G) :
    highFull s g G ⊆ spike s (Module.finrank ℚ K) (primeWeight g) F ∪
      gapSet s (primeWeight g) (exp ((s.m:ℝ)^2)) := by
  rintro z ⟨hz,high⟩
  by_cases loss : 1/(s.m:ℝ) ≤ s.L.weight (exp z) (primeWeight g) -
      s.core.weight (exp z) (primeWeight g)
  · exact Or.inr ⟨hz,loss⟩
  refine Or.inl ⟨hz.2,?_⟩
  have gap := div_le_div_of_nonneg_right h (Nat.cast_nonneg s.m : 0 ≤ (s.m:ℝ))
  rw [add_div,show (2:ℝ) = 1+1 by norm_num,add_div] at gap
  linarith only [gap,loss,high,correction (s := s) (exp_pos z) hz.2 g]

theorem transfer {s : Scale q sa} {F G B : ℝ} (h : F+2 ≤ G) (hb : 0 ≤ B)
    (hs : volume (exceptions K s F) ≤ ENNReal.ofReal B) :
    volume (fullSet K s G) ≤ ENNReal.ofReal (B+2*Module.finrank ℚ K) := by
  let T (g : Gal(K/ℚ)) := gapSet s (primeWeight g) (exp ((s.m:ℝ)^2))
  have sub : fullSet K s G ⊆ exceptions K s F ∪ ⋃ g, T g := by
    intro z hz
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hz
    rcases compare h hg with good|lost
    · exact Or.inl (Set.mem_iUnion.mpr ⟨g,good⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨g,lost⟩)
  rw [ENNReal.ofReal_add hb (by positivity)]
  exact (measure_mono sub).trans ((measure_union_le ..).trans
    (add_le_add hs (group_bound T (by norm_num)
      (fun g => long_gap s _ (primeWeight_le g)))))

theorem full (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ s in Scale.large Q.q sa,
      volume (fullSet K s (A*log s.m)) ≤ ENNReal.ofReal B := by
  obtain ⟨A,B,ha,hb,late⟩ := simultaneous Q hq sa
  refine ⟨A+2,B+2*Module.finrank ℚ K,by positivity,by positivity,?_⟩
  filter_upwards [late, (tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop 1)] with s hs h
  apply transfer _ hb.le hs
  change 1 ≤ log s.m at h
  linarith only [h]

#print axioms compare
#print axioms transfer
#print axioms full
end OrbArithmetic.Points
