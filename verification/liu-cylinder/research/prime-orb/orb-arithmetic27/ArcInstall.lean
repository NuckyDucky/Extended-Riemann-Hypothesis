import ArcTune

/-! ## Low installation with a retained radius. Adapted from FieldTarget.OrbitLow. -/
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
open private ample from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final

def fineRadius (C : ℕ) (m : ℝ) (hm : 100 ≤ m) : Radius where
  outer := exp (-(depth C m))^2
  outer_pos := pow_pos (exp_pos _) _
  outer_small := by
    have h1 : 1 ≤ m := by linarith
    have h2 : exp (-(depth C m)) ≤ 1/100 := by
      refine le_trans ?_ (one_div_le_one_div_of_le (by norm_num) hm)
      rw [← exact_size C (zero_lt_one.trans_le h1)]
      exact le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (one_le_pow₀ h1))
    nlinarith only [h2,exp_pos (-(depth C m))]

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

structure Ready (Q : DigitPrime K) (C : ℕ) (s : Scale Q.q sa) : Prop where
  tall : 100 ≤ (s.m:ℝ)
  big : 16*log Q.q+100 ≤ (s.m:ℝ)
  wide : 12*(log Q.q+8) ≤ (s.b:ℝ)
  fit : depth C s.m ≤ s.b

theorem low [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) (Q : DigitPrime K)
    {s : Scale Q.q sa} {C k : ℕ} (ok : Ready Q (C+k) s) :
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n / (s.m : ℝ)^k ∧
        S.Charged V P (n * High.budget s) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), Tube (fineRadius (C+k) s.m ok.tall).outer s h⁻¹ V S (h • y j)) := by
  have hL := log_nonneg (show (1:ℝ) ≤ Q.q by exact_mod_cast Q.q_one_lt.le)
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  obtain ⟨r,hg,ht'⟩ := resolution hL ok.big ok.wide (one_le_pow₀ hm)
    ok.fit (exact_size (C+k) (zero_lt_one.trans_le hm))
  have hB : (s.m : ℝ) ^ C ≤ (s.m : ℝ) ^ (C+k) :=
    pow_le_pow_right₀ hm (Nat.le_add_right _ _)
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  refine ⟨r.sensors lows,OrbitLow.cost hm ht' ha.low P,
    Resolution.charged ht' (ha.low.mono le_rfl hB) P
      (ample (Nat.cast_nonneg n) hm ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,?_⟩
  change ∀ h j, Tube (exp (-(depth (C+k) s.m))^2) s h⁻¹ V _ (h • y j)
  rw [← hg]
  exact tube tr ha (r.reaches lows)

open private eventually_log from OrbitSchedule
lemma ready (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Ready Q C s := by
  filter_upwards [Scale.tendsto_m_real.eventually (eventually_ge_atTop 100),
    Scale.tendsto_m_real.eventually (eventually_ge_atTop (16*log Q.q+100)),
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (12*(log Q.q+8))),
    eventually_log (3*(C:ℝ)+1)] with s h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

#print axioms low
#print axioms ready
end OrbArithmetic.Points
