import OrbGapSlope
import OrbLink

/-! Quantitative separation at the same field, scale, band and weight. -/
noncomputable section
namespace PrimeOrb.Separation
open Filter Real Finset NumberField
open OrbArithmetic.Points OrbArithmetic.Moving OrbArithmetic.Common
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget AggregateReceiver LipschitzTest
open FieldTarget.LiuOneWeight (θ)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Type} [Fintype ι] {q j : ℕ} {P : ScaleParams} {s : Scale q P}
    {d : ℕ} {w : Nat.Primes → ℝ} {R : ℝ}
open FieldTarget.PrimePairs.RelativeSelector PrimeHorn PrimeHorn.CylinderAudit
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

theorem original (k : Type) [Field k] [NumberField k] (i : k →+* K) :
    ∀ᶠ b : ℕ in atTop, Matches K b 2 (LiuOneWeight.weight k) := by
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  have ht := LiuOneWeight.range.1.le
  have hu : θ < 1 := LiuOneWeight.range.2.trans_lt (by norm_num)
  obtain ⟨N,hN⟩ := ((eventually_cofinite.mp (Intrinsic.same i)).image Subtype.val).bddAbove
  filter_upwards [eventually_gt_atTop N] with b hb
  refine ⟨Gal(K/ℚ),inferInstance,id,Embedded.coefficient i θ,
    fun g => (Embedded.coefficient_pos _ ht hu g).le,Embedded.mass_one _ ht hu,?_⟩
  intro p hp
  by_contra ne
  exact hb.not_ge (hp.trans (hN (Set.mem_image_of_mem _ ne)))

theorem intrinsic (k : Type) [Field k] [NumberField k]
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j) (hr : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ (P : ScaleParams) (s : Scale q P), P.J = j ∧ P.c < δ ∧ s.b = q^n ∧ Whole s ∧
        Gap s 2 (LiuOneWeight.weight k) R ∧
        Reading (RationalNormalClosure k) s 2 (LiuOneWeight.weight k) := by
  let L := RationalNormalClosure k
  filter_upwards [every_power L hp hq hj hr,(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
    (original k (algebraMap k L))] with n alln ok δ hd
  obtain ⟨P,s,e,t,b,h,cap⟩ := alln δ hd
  have l : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [← b] at ok
  exact ⟨P,s,e,t,b,h,cap 2 (by decide) (by omega) _ ok⟩

local notation "E" => Discriminant23GaloisField

theorem average23 (b : ℕ) : Matches E b 6 (derivedAverage E) := by
  refine ⟨Layer Sextic.inc,inferInstance,fun g => g.val,fun _ => 1/2,
    fun _ => by norm_num,?_,?_⟩
  · rw [sum_const,card_univ,Sextic.count,nsmul_eq_mul]
    norm_num
  · intro p _
    rw [Sextic.mean23,AxisLayer.mean,Sextic.count,discriminant23_galois_field_finrank,
      OrbArithmetic.Common.blend,← Finset.mul_sum]
    push_cast
    ring

theorem same_sextic (k : Type) [Field k] [NumberField k] (i : k →+* E)
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j) (hr : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ (P : ScaleParams) (s : Scale q P), P.J = j ∧ P.c < δ ∧ s.b = q^n ∧ Whole s ∧
        (Gap s 6 (derivedAverage E) R ∧ Reading E s 6 (derivedAverage E)) ∧
        (Gap s 2 (LiuOneWeight.weight k) R ∧ Reading E s 2 (LiuOneWeight.weight k)) := by
  filter_upwards [every_power E hp hq hj hr,(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
    (original k i)] with n alln ok δ hd
  obtain ⟨P,s,e,t,b,h,cap⟩ := alln δ hd
  rw [← b] at ok
  have deg := discriminant23_galois_field_finrank
  exact ⟨P,s,e,t,b,h,cap 6 (by decide) (by rw [deg];decide) _ (average23 _),
    cap 2 (by decide) (by rw [deg];decide) _ ok⟩

#print axioms original
#print axioms intrinsic
#print axioms average23
#print axioms same_sextic
end PrimeOrb.Separation
