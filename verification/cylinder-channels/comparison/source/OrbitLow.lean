/-
Adapted from OpenAI math, Activation/Low/Expense.lean and Final.lean,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We separate the actual count of low signals from the resolution bound.
-/
import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Expense
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Test

namespace FieldTarget.OrbitLow
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open private grouped bar_empty read_support from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Expense
open private eligible ample from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}

/-- Keep the original count while tuning each individual allowance at higher precision. -/
theorem cost [Mask.Law] [Sensors.Law] {A : Type} [Field A]
    {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n C k : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {M b m : ℝ} {r : Resolution}
    (hm : 1 ≤ m) (ht : r.Tuned (log Q.q) (m ^ (C+k)) b)
    (hok : LowOK V n lows M (m ^ C)) (P : Pricing (𝓞 K) A) :
    (r.sensors lows).bar V P ≤ P.price.center V + charge lows + n / m ^ k := by
  have hm0 := zero_lt_one.trans_le hm
  have hB : m ^ C ≤ m ^ (C+k) := pow_le_pow_right₀ hm (Nat.le_add_right _ _)
  have lift := hok.mono le_rfl hB
  have err : ∑ _ : ι, (1 / m ^ (C+k)) ≤ n / m ^ k := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
      div_le_div_iff₀ ht.bound_pos (pow_pos hm0 k), pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hok.card (pow_pos hm0 k).le
  choose g hn hi hc hg using fun i =>
    r.install _ ht (lift.card_S_le i) (lift.v_le i)
  refine (grouped _ .empty _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · intro j
    exact ⟨_, read_support hok _ j.1, Or.inr ⟨j.1, rfl, hg _ j.2⟩⟩
  · rw [bar_empty, add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [Finset.sum_add_distrib]
    exact add_le_add_right err _

/-- For any fixed k the same coverage, eligibility and charge bound coexist
with a normalized installation error at most m⁻ᵏ. -/
theorem install [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) (Q : DigitPrime K)
    (sa : ScaleParams) (C k : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n / (s.m : ℝ)^k ∧
        S.Charged V P (n * High.budget s) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j)) := by
  filter_upwards [Scale.tendsto_b_real.eventually
    (Resolution.eventually_tuned (log Q.q) (sa.J * (C+k)))] with s hs
  obtain ⟨r,ht⟩ := hs
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ (C+k)) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul]
    exact ht
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hB : (s.m : ℝ) ^ C ≤ (s.m : ℝ) ^ (C+k) :=
    pow_le_pow_right₀ hm (Nat.le_add_right _ _)
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  exact ⟨r.sensors lows, cost hm ht' ha.low P,
    Resolution.charged ht' (ha.low.mono le_rfl hB) P
      (ample (Nat.cast_nonneg n) hm ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,
    eligible tr ha hρ (r.reaches lows)⟩

end FieldTarget.OrbitLow

#print axioms FieldTarget.OrbitLow.cost
#print axioms FieldTarget.OrbitLow.install
