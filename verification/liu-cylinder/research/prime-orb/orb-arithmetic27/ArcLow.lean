import ArcHorizon

/-! ## The low digit construction uniform in both scale parameters
Adapted from OpenAI math Resonance/Integration/{Foundation,Realization,Digits}
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. -/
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
open Reflection.Mirror

lemma ample (x : ℝ) : ∀ᶠ z in horizon q, ∀ d : Digit z.2, x ≤ d.R := by
  filter_upwards [tl.eventually (eventually_ge_atTop x)] with z h d
  have hl : 0 ≤ log z.2.m := log_nonneg (by exact_mod_cast z.2.m_pos)
  exact (show x ≤ log z.2.m from h).trans ((le_add_of_nonneg_left zero_le_one).trans
    ((le_self_pow₀ (le_add_of_nonneg_right hl) (by decide : 20 ≠ 0)).trans d.R_lower))

lemma tuned (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ z in horizon Q.q, ∀ d : Digit z.2, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [ample (1000 * (Q.q : ℝ) ^ 2),
    ample (Real.exp Q.q),
    ample (Real.exp (Initial.height Q)), ample x,
    tb.eventually (eventually_ge_atTop (Initial.height Q))]
    with z h₁ h₂ h₃ h₄ h₅ d
  let s := z.2
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  exact ⟨p,
    { prime_large := hq
      B := rfl
      k := rfl
      input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
      input_le := h₅
      prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d)
      secant := h₁ d },
    h₄ d⟩

lemma realize (Q : DigitPrime K) (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) :
    ∀ᶠ z in horizon Q.q, ∀ d : Digit z.2,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [tuned Q hq b] with z hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

def CanLow (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ z in horizon Q.q, let s := z.2
    ∀ (d : Digit s) (F : Profile), d.low → ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z

theorem lows (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLow Q H J := by
    refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq] with z h₀ s d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩

#print axioms lows
end OrbArithmetic.Varying
