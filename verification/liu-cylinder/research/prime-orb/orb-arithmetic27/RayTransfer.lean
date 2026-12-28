import RayWindow

/-! ## Uniform control of the prime score for short weighted tests -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points Varying

def center (K : Type) [Field K] [NumberField K] (h : ℝ) : ℝ := h / Module.finrank ℚ K

def control (K : Type) [Field K] [NumberField K] (h T R W ε : ℝ) : Prop :=
  ∀ f, ShortTest h T f →
    volume {t ∈ Set.Icc (T-R) (T+R) | ∃ g : Gal(K/ℚ),
      center K h + ε < score (strip T) (ordinary g) t f} ≤ ENNReal.ofReal W

variable {K : Type} [Field K] [NumberField K]

lemma h_one (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) : 1 ≤ log Q.q :=
  (le_log_iff_exp_le (by exact_mod_cast Q.prime_q.pos)).mpr
    (by linarith only [exp_one_lt_three,show (1000000:ℝ) ≤ Q.q by exact_mod_cast hq])

theorem transfer [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (P : ℕ) (W : ℝ), 100 ≤ P ∧ 0 < W ∧
      ∀ R : ℝ, 0 ≤ R → ∀ᶠ T : ℝ in atTop, control K (log Q.q) T R W (loss P T) := by
  have hp : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨D,A,W,nd,_,ha,hw,lateB⟩ := bands_wide 40 Q hq
  refine ⟨D*51+1+1,W*Module.finrank ℚ K,by omega,by positivity,?_⟩
  intro R hr
  have lim : Tendsto (fun T : ℝ => T-R) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+R)] with T le
    exact le_sub_iff_add_le.mpr le
  filter_upwards [late (h_one Q hq),tendsto_log_atTop.eventually (eventually_ge_atTop R),
    eventually_ge_atTop (A*floorScale R+3),lim.eventually lateB] with T s r allow cap f hf
  let S (g : Gal(K/ℚ)) := {t ∈ Set.Icc (T-R) (T+R) |
    center K (log Q.q) + loss (D*51+1+1) T < score (strip T) (ordinary g) t f}
  refine (measure_mono (t := ⋃ g, S g) ?_).trans (group_bound _ hw.le ?_)
  · rintro t ⟨ht,g,hg⟩
    exact Set.mem_iUnion.mpr ⟨g,ht,hg⟩
  intro g
  obtain ⟨L,fl,n,sub,bound⟩ := s.rounded hp rfl g hf (T+R)
  have cd : (L.card:ℝ) ≤ exp (30*(T-R)) := by rw [n]; exact s.band_size hr r
  refine (measure_mono ?_).trans (cap L fl (sub.trans (s.inside nd hr r)) cd)
  rintro t ⟨ht,hg⟩
  refine ⟨s.base_cover hr r ht,g,?_⟩
  unfold center at hg
  linarith only [hg,bound t ht.2,s.price (P := D*51+1) ha.le (by omega) hr r allow]

#print axioms transfer
end OrbArithmetic.Sharp
