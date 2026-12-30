import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Expense
/- Adapted from openai/math Activation/Low/{Statement,Final,Expense}.lean
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0, see UPSTREAM-LICENSE.txt.
   Enlarge the tuning bound but keep the original count of signals. -/
noncomputable section
namespace Orbit23
set_option linter.concreteInstances false
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open Filter Real LowSensors
open private eligible ample from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final
open private Sensors.grouped Sensors.bar_empty Resolution.read_support from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Expense

private lemma tuned_cost {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {E ι : Type} [Fintype ι]
    {r : Resolution} {b B M : ℝ} {n : ℕ}
    {V : View Plane E} {lows : ι → Low Q E}
    [Mask.Law] [Sensors.Law] [Finite E] [Nonempty E] {A : Type} [Field A]
    (ht : r.Tuned (log Q.q) (B * b) b) (hok : LowOK V n lows M (B * b))
    (count : (Fintype.card ι : ℝ) ≤ n * B) (P : Pricing (𝓞 K) A) :
    (r.sensors lows).bar V P ≤ P.price.center V + charge lows + (n : ℝ) / b := by
  have err : ∑ _ : ι, (1 / (B * b)) ≤ (n : ℝ) / b := by
    have hb : b ≠ 0 := by linarith only [ht.large]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
      div_le_iff₀ ht.bound_pos, mul_comm B b, ← mul_assoc, div_mul_cancel₀ _ hb]
    exact count
  choose g hn hi hc hg using fun i =>
    r.install _ ht (hok.card_S_le i) (hok.v_le i)
  refine (Sensors.grouped _ .empty _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · intro j
    exact ⟨_, Resolution.read_support hok _ j.1, Or.inr ⟨j.1, rfl, hg _ j.2⟩⟩
  · rw [Sensors.bar_empty, add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [Finset.sum_add_distrib]
    exact add_le_add_right err _

theorem low_tuned [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) :
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + (n : ℝ) / s.b ∧
        S.Charged V P (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j)) := by
  intro K _ _ Q sa C
  filter_upwards [Scale.tendsto_b_real.eventually
    (Resolution.eventually_tuned (log Q.q) (sa.J * C + 1))] with s hs
  obtain ⟨r, ht⟩ := hs
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ C * s.b) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul, ← pow_succ]
    exact ht
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  have up : (s.m : ℝ)^C ≤ (s.m : ℝ)^C * s.b :=
    le_mul_of_one_le_right (by positivity) (by linarith only [ht'.large])
  have lifted : LowOK V n lows ((s.m : ℝ)^2 * (s.b : ℝ)^50) ((s.m : ℝ)^C * s.b) :=
    ⟨ha.low.holds,ha.low.budget,ha.low.card.trans (mul_le_mul_of_nonneg_left up (by positivity)),
      fun i => (ha.low.v_le i).trans up,fun i => (ha.low.inv_s_le i).trans up,
      fun i => (ha.low.card_S_le i).trans up⟩
  exact ⟨r.sensors lows, tuned_cost ht' lifted ha.low.card P,
    Resolution.charged ht' lifted P
      (ample (Nat.cast_nonneg n) (by exact_mod_cast s.m_pos) ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,
    eligible tr ha hρ (r.reaches lows)⟩

#print axioms low_tuned
end Orbit23
