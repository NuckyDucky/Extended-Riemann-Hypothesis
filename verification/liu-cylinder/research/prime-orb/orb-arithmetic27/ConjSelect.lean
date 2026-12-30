import ConjPlaces

/-! ## Choose one low scale for all finite sets of available directions -/
noncomputable section
namespace OrbArithmetic.Directions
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
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

variable {K L A : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
open private cutoff_small from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
open AxisGrowth (Base)

omit [IsGalois ℚ K] in
lemma lower_all {k : ℕ} (hk : 0 < k)
    (den : ∀ g : Gal(K/ℚ), Density d (primeWeight g)) (B : Band) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ Ω : Finset (Gal(K/ℚ)), Ω.card = k →
      k * (B.logLength / d) - 1 ≤ ∑ u ∈ Ω, B.weight x (primeWeight u) := by
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ g : Gal(K/ℚ),
      B.logLength/d - 1/k ≤ B.weight x (primeWeight g) :=
    eventually_all.mpr fun g => den g B _ (sub_lt_self _ (by positivity))
  filter_upwards [h] with x hx Ω hΩ
  calc
    _ = ∑ _g ∈ Ω, (B.logLength/d - 1/k) := by
      rw [Finset.sum_const,hΩ,nsmul_eq_mul,mul_sub,mul_one_div_cancel (by positivity : (k:ℝ) ≠ 0)]
    _ ≤ _ := Finset.sum_le_sum fun g _ => hx g

omit [IsGalois ℚ K] in
lemma choose_strip (j : ℕ) {U N C : ℝ} (hn : 0 < N) {k : ℕ} (hk : 0 < k)
    (ha : ∀ g : Gal(K/ℚ), Base s d (primeWeight g))
    (den : ∀ g : Gal(K/ℚ), Density d (primeWeight g))
    (hlen : C * √(log s.m) + ask d j τ + 2 ≤ k * (B.logLength / d)) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / s.b ∧ (∀ x ∈ B.carrier, b < x) ∧
      b*U ≤ exp (-τ)*decay j*N/8 ∧
      ∀ x ∈ Set.Icc (cut d j b) (9*b),
        (∀ g : Gal(K/ℚ), ∀ Ω : Finset (Gal(K/ℚ)), Ω.card = k →
          height s d C + ask d j τ ≤ s.m*s.core.weight x (primeWeight g) +
           ∑ u ∈ Ω, B.weight x (primeWeight u)) ∧
        ∀ p ∈ s.core.primes x, s.m < p.val := by
  have good := (eventually_all.mpr (fun g => (show ∀ᶠ x in 𝓝[>] (0:ℝ),
    log q / d - 1 / s.m ≤ s.core.weight x (primeWeight g) from ha g))).and
      ((lower_all hk den B).and (cutoff_small s.core s.m))
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  have cheap : ∀ᶠ b : ℝ in 𝓝 0, b*U ≤ exp (-τ)*decay j*N/8 := by
    have h : 0*U < exp (-τ)*decay j*N/8 := by rw [zero_mul]; have := decay_pos j; positivity
    exact (continuous_id'.mul continuous_const).continuousAt.eventually (ge_mem_nhds h)
  have hs' : 0 < 1 / (s.b:ℝ) := one_div_pos.mpr (by exact_mod_cast s.b_pos)
  have hsmall : ∀ᶠ b in 𝓝 (0:ℝ), b < 1 / (s.b:ℝ) ∧ b < v/9 :=
    (eventually_lt_nhds hs').and (eventually_lt_nhds (div_pos hv (by norm_num : (0:ℝ)<9)))
  obtain ⟨b,hb,hbB,hold,hle,hv'⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and ((tiny_below B).and
    ((cheap.and hsmall).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨b,hb,hle,hbB,hold,?_⟩
  intro x hx
  obtain ⟨hxa,hxb,hc⟩ := hs (show x ∈ Set.Ioo 0 v from
    ⟨(cut_pos d j hb).trans_le hx.1,hx.2.trans_lt (by linarith only [hv'])⟩)
  refine ⟨?_,hc⟩
  intro g Ω hΩ
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hxa' := mul_le_mul_of_nonneg_left (hxa g) hm.le
  rw [mul_sub,mul_one_div_cancel hm.ne'] at hxa'
  unfold height
  linarith only [hxa',hxb Ω hΩ,hlen]

#print axioms lower_all
#print axioms choose_strip
end OrbArithmetic.Directions
