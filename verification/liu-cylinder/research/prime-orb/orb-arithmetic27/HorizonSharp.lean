import HorizonArea
import WidthBridge

/-! ## Class estimates using only the ordinary characteristic-277 sum

The last steps reuse RayWide, WidthBridge and WidthChebotarev. The test comes
from universal high-digit pricing and qualitative analytic density.
-/
noncomputable section
namespace OrbArithmetic.Sharp.FromChannel
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

variable {K : Type} [Field K] [NumberField K]
open OrbArithmetic.Sharp.FromWindows
open OrbArithmetic.Varying

variable [IsGalois ℚ K]

theorem bands (N : ℕ) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (D : ℕ) (A W : ℝ), N ≤ D ∧ 0 < D ∧ 0 < A ∧ 0 < W ∧
      ∀ᶠ T : ℝ in atTop, ∀ L : Band, L.Fundamental Q.q →
        L.carrier ⊆ Set.Icc (1/T^D) (T^D) → (L.card:ℝ) ≤ exp (30*T) →
        volume (excessSet K Q.q L T (A*T^(D*51+1)/exp (T/2))) ≤ ENNReal.ofReal W := by
  obtain ⟨D₀,B,A,W,hd₀,ha,hw,bound⟩ := Horizon.volume_bound Q hq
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
  rw [← Measure.measure_preimage_neg volume (fullSet K s (A*log s.m))] at cap
  refine le_trans (measure_mono ?_) cap
  rintro t ⟨ht',g,hg⟩
  refine Set.mem_iUnion.mpr ⟨g,G.location eb em ht',?_⟩
  rw [em,eL]
  exact (add_le_add le_rfl (G.price ha)).trans hg

theorem tests (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Testing K := by
  intro Q hq
  have hp : 0 < (Q.q:ℝ) := by exact_mod_cast Q.prime_q.pos
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨D,A,W,nd,_,ha,hw,lateB⟩ := bands 40 Q hq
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
#print axioms bands
end OrbArithmetic.Sharp.FromChannel
