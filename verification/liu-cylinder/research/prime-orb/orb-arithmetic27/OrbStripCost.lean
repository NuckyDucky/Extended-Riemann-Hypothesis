import OrbBack

/-!
## Pay for one strip, including the charge held by the previous family

Fix the density bounds and the old charge first. Only then choose b.
The global gain law is applied with the genuine old and new sensors.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

open private cutoff_small from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
open AxisGrowth (Base)

lemma tiny_below (B : Band) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ B.carrier, b < x := by
  rcases Set.eq_empty_or_nonempty B.carrier with he|hne
  · simp [he]
  obtain ⟨x,hx,hmin⟩ := B.isCompact.exists_isLeast hne
  filter_upwards [(eventually_lt_nhds (B.pos_of_mem hx)).filter_mono
    nhdsWithin_le_nhds] with b hb t ht
  exact lt_of_lt_of_le hb (hmin ht)

lemma ask_min (d j : ℕ) (hτ : 0 ≤ τ) : 1 ≤ ask d j τ / 2 := by
  unfold ask
  linarith only [hτ,Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) j]

lemma strip_cost (d j : ℕ) (hb : 0 < b) {U N : ℝ} (hn : 0 < N)
    (hold : b*U ≤ exp (-τ)*decay j*N/8) :
    b * (U + 4*exp (-(ask d j τ/2))*(N*(1/cut d j b))) ≤ exp (-τ)*decay j*N/4 := by
  have e : exp (-(ask d j τ/2)) = ratio d * decay j ^ 2 * exp (-τ) * exp (-10) := by
    unfold ratio decay
    rw [← exp_natCast_mul,← exp_add,← exp_add,← exp_add]
    congr 1
    unfold ask
    push_cast
    ring
  have hp : (1024:ℝ) ≤ exp 10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) 10
    rw [← exp_natCast_mul] at hh
    norm_num at hh
    exact hh
  have h10 : 128 * exp (-10) ≤ 1/8 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [hp]
  rw [mul_add,e]
  have exactCost : b * (4 * (ratio d * decay j ^ 2 * exp (-τ) * exp (-10)) *
      (N * (1/cut d j b))) = 128*exp (-10)*(exp (-τ)*decay j*N) := by
    have := ratio_pos d
    have := decay_pos j
    unfold cut
    field_simp
    ring
  rw [exactCost]
  have := decay_pos j
  linarith only [hold,mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ exp (-τ)*decay j*N)]

/-- Tiny scales can be chosen separately at each finite step. -/
lemma select_strip {g : Gal(K/ℚ)} (j : ℕ) {U N C : ℝ} (hn : 0 < N)
    (ha : Base s d (primeWeight g)) (hd : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hlen : C * √(log s.m) + ask d j τ + 2 ≤ B.logLength / d) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / s.b ∧ (∀ x ∈ B.carrier, b < x) ∧
      b*U ≤ exp (-τ)*decay j*N/8 ∧
      ∀ x ∈ Set.Icc (cut d j b) (9*b),
        height s d C + ask d j τ ≤ s.m*s.core.weight x (primeWeight g) +
          B.weight x (primeWeight (1 : Gal(K/ℚ))) ∧
        ∀ p ∈ s.core.primes x, s.m < p.val := by
  have good := ha.and ((hd B (B.logLength/d-1) (by linarith)).and (cutoff_small s.core s.m))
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
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hxa' := mul_le_mul_of_nonneg_left hxa hm.le
  rw [mul_sub,mul_one_div_cancel hm.ne'] at hxa'
  unfold height
  linarith only [hxa',hxb,hlen]

#print axioms strip_cost
#print axioms select_strip
end OrbArithmetic.Windows
