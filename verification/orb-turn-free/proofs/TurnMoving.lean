import TurnGeometry
import TurnClass
import OrbitFrobChebotarev
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

/-!
Fixed-band proof. The layer specialization adapts Orbit23.rates
(ordered23/comparison/BandRates.lean) with Paper.one_turn. The geometric
construction adapts OrbArithmetic.Moving.shrink (MovingBand.lean) and
the maximality step of OrbGapSlope.lean, using testability alone.
The scale and prime API are from OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace PrimeOrb.TurnOwn
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs.RelativeSelector
open AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Sampling
open scoped Topology Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
set_option linter.concreteInstances false
local notation "K₀" => Discriminant23GaloisField
variable {q : ℕ} {P : ScaleParams}

theorem fixed_band (B : Band) {c : ℝ} (hc : c < B.logLength / 6) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), c ≤ B.weight y (derivedAverage K₀) := by
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  obtain ⟨f,hf,_⟩ := existsContinuation K₀
  obtain ⟨F,hF,_⟩ := existsContinuation (discriminant23QuadraticSubfield : Type)
  obtain ⟨x,hx⟩ := Paper.one_turn
  have an := AxisLayer.analytic Sextic.inc hf hF nz
  rw [← Sextic.mean23,hx,discriminant23_galois_field_finrank] at an
  rw [hx]
  exact OrbitFrob.band_lower (by decide) an B (by norm_num; exact hc)

theorem shrink_whole {s : Scale q P} (hp : q.Prime) (test : Testable s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U : ScaleParams) (z : Scale q U), U.J = P.J ∧ U.c < δ ∧
      z.b = s.b ∧ z.X = s.X ∧ Separation.Whole z ∧ 1 ∈ z.H.carrier := by
  let d := 1/(4*((s.b:ℝ)*s.X))
  have x := s.X_pos
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have dp : 0 < d := by unfold d; positivity
  have t : 1 < 1+d := lt_add_of_pos_right _ dp
  let D := Band.single zero_lt_one t
  have carrier : D.carrier = Set.Icc 1 (1+d) := Band.carrier_single _ _
  have phase (r) (hr : r ∈ D.carrier) : Phase s r := by
    rw [carrier] at hr
    change |r-1| ≤ d
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith only [hr.2]
  have m := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let c := min (δ/2) (min (log s.m) (min (1/log s.m) (log (1+d))))
  have p : 0 < c := by
    unfold c
    exact lt_min (half_pos hδ) (lt_min m (lt_min (one_div_pos.mpr m) (log_pos t)))
  have cap : c ≤ δ/2 ∧ c ≤ log s.m ∧ c ≤ 1/log s.m ∧ c ≤ log (1+d) := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  have card : D.card = 1 := Band.card_single _ _
  have ok : RegularH s.b s.m c D := by
    refine ⟨fun r hr => phase_inside s (phase r hr),?_,?_,?_⟩
    · rw [card,Nat.cast_one]
      exact (le_div_iff₀ m).mp cap.2.2.1
    · rw [card,Nat.cast_one,le_inv_mul_iff₀ p,mul_one]
      exact cap.2.1
    · intro i hi
      have eq : i = (1,1+d) := Finset.mem_singleton.mp hi
      rw [eq]
      simpa using cap.2.2.2
  let U : ScaleParams := ⟨P.J,P.J_large,c,p⟩
  let z : Scale q U := ⟨s.b,s.m,s.u,s.b_ge,s.m_eq,s.m_pow,s.L,s.core,D,s.regL,ok⟩
  refine ⟨U,z,rfl,cap.1.trans_lt (half_lt_self hδ),rfl,rfl,⟨card,carrier,?_⟩,?_⟩
  · intro T sub u hu v hv w hw
    exact test.2.2.maximal hp T sub (phase u hu) (phase v hv) hw
  · change (1 : ℝ) ∈ D.carrier
    rw [carrier]
    exact ⟨le_rfl,t.le⟩

theorem moving_parameters {j : ℕ} {R : ℝ}
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j) (hr : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ (P : ScaleParams) (s : Scale q P), P.J = j ∧ P.c < δ ∧ s.b = q^n ∧
        PrimeOrb.Separation.Whole s ∧
        ∀ u ∈ s.H.carrier, log q + 6 * (s.b/(s.m:ℝ) + R) < Paper.turnMass s u := by
  let L := log q + 6 * (1 + R) + 1
  have pos : 1 < exp L := one_lt_exp_iff.mpr (by unfold L; linarith)
  let B := Band.single zero_lt_one pos
  let c := (log q + 6 * (1 + R)) / 6 + 1/12
  have len : c < B.logLength / 6 := by
    unfold B c
    rw [Band.logLength_single,log_exp,log_one]
    unfold L
    linarith
  obtain ⟨v,hv,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (fixed_band B len)
  change 0 < v at hv
  have late : ∀ᶠ s in Scale.large q (params q j hq hj), exp L ≤ (s.b:ℝ) ∧ 1 / s.X < v := by
    filter_upwards [Scale.tendsto_b_real.eventually (eventually_ge_atTop (exp L)),
      Scale.tendsto_X.eventually (eventually_gt_atTop (1/v))] with s h k
    exact ⟨h,(div_lt_iff₀ s.X_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hv).mp k)⟩
  rw [Scale.large,eventually_comap] at late
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually late] with n hn big
  intro δ hδ
  obtain ⟨s,hb,test⟩ := Peak.example_scale hp hq hj n hn
  obtain ⟨hL,hv'⟩ := big s hb
  obtain ⟨U,z,e,sm,b,x,whole,one⟩ := shrink_whole hp test hδ
  refine ⟨U,z,e,sm,b.trans hb,whole,?_⟩
  have low : c ≤ B.weight (1/z.X) (derivedAverage K₀) := by
    rw [x]
    exact good (show 1/s.X ∈ Set.Ioo 0 v from ⟨one_div_pos.mpr s.X_pos,hv'⟩)
  have sub : B.carrier ⊆ Set.Icc (1/(z.b:ℝ)) (z.b:ℝ) := by
    unfold B
    rw [Band.carrier_single,b]
    exact Set.Icc_subset_Icc (by
      have hb1 : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
      simpa using one_div_le_one_div_of_le zero_lt_one hb1) hL
  have hnw : ∀ p, 0 ≤ derivedAverage K₀ p := by
    obtain ⟨a,ha⟩ := Paper.one_turn
    rw [ha]
    exact primeWeight_nonneg a.val
  have tiny : z.b / (z.m:ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast z.m_pos : 0 < (z.m:ℝ))).mpr (by exact_mod_cast z.b_le_m)
  intro u hu
  rw [Paper.turn_band _ _ hu]
  have bound := low.trans (whole.2.2 B sub 1 one u hu _ hnw)
  unfold c at bound
  linarith only [bound,tiny]

end PrimeOrb.TurnOwn
end
#print axioms PrimeOrb.TurnOwn.fixed_band
#print axioms PrimeOrb.TurnOwn.shrink_whole
#print axioms PrimeOrb.TurnOwn.moving_parameters
