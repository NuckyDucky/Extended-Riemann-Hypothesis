import WidthTested
import WidthBridge

/-! ## The fixed-width receiver supplies the prime-count input

The last steps reuse the arguments of RayTransfer, RayClose, RayBoot, RayResult,
RayExtend, RayCount and RayChebotarev with the needed input made explicit.
-/
noncomputable section
namespace OrbArithmetic.Sharp.FromWindows
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

variable {K : Type} [Field K] [NumberField K]

theorem tests (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Testing K := by
  intro Q hq
  have hp : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨D,A,W,nd,_,ha,hw,lateB⟩ := OrbArithmetic.Width.Intervals.tested_bands 40 Q hq
  refine ⟨D*51+1+1,W*Module.finrank ℚ K,by omega,by positivity,?_⟩
  intro R hr
  have lim : Tendsto (fun T : ℝ => T-R) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+R)] with T le
    exact le_sub_iff_add_le.mpr le
  filter_upwards [Sharp.late (h_one Q hq),tendsto_log_atTop.eventually (eventually_ge_atTop R),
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

theorem chebotarev (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (A : ℝ), 100 ≤ M ∧ 1 ≤ A ∧
      (∀ X ≥ (2:ℝ), ∀ Y ≥ X, ClassEstimate K (betweenPrimes X Y) (Y-X)
         (∫ v in X..Y, 1/log v) (A*√Y*log Y^M) (A*√Y*log Y^(M-1))) ∧
      ∀ Y ≥ (3:ℝ), ClassEstimate K (through Y) Y (Li Y)
         ((A+3)*√Y*log Y^M) ((A+3)*√Y*log Y^(M-1)) :=
  classes_from K (tests K)

theorem split_interval (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (A : ℝ), 100 ≤ M ∧ 1 ≤ A ∧
      ∀ X ≥ (2:ℝ), ∀ Y ≥ X,
        |(((betweenPrimes X Y).filter (Splits K)).card:ℝ) -
         (∫ v in X..Y, 1/log v)/Module.finrank ℚ K| ≤ A*√Y*log Y^(M-1) := by
  obtain ⟨M,A,m,a,h⟩ := primes_from K (tests K)
  refine ⟨M,A,m,a,fun X x Y y => ?_⟩
  have e := (h X x Y y 1).2
  simpa only [mass_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using e

#print axioms tests
#print axioms chebotarev
#print axioms split_interval
end OrbArithmetic.Sharp.FromWindows
