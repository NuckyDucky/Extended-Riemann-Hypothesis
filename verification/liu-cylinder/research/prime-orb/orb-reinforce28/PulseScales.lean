import PulseReceiver
import EnvelopeScale

/-! ## Realize the receiver on every sufficiently large regular power

The existence of the scale and the eventual inequality are proved
separately. No existence of a prime excess is assumed or inferred.
-/
noncomputable section
namespace OrbArithmetic.ByPulse
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open PrimeOrb.Pulse (copies)
open scoped Classical
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [NumberField K]

lemma on_powers {q J : ℕ} (hp : q.Prime) (hq : 1 ≤ log ((q^2:ℕ):ℝ)) (hj : 100000 ≤ J)
    {U : Scale q (Sampling.params (q^2) J hq hj) → Prop}
    (h : ∀ᶠ s in Scale.large q (Sampling.params (q^2) J hq hj), U s) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Scale q (Sampling.params (q^2) J hq hj),
      s.b = (q^2)^n ∧ s.m = (q^2)^(n*J) ∧ U s := by
  rw [Scale.large,eventually_comap] at h
  have ht : 1 < q^2 := one_lt_pow₀ hp.one_lt (by decide)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_pow_atTop_atTop_of_one_lt ht).eventually h] with n hn late
  obtain ⟨s,hs⟩ := OrbArithmetic.Envelope.auxiliary hp hq hj n hn
  refine ⟨s,hs,?_,late s hs⟩
  rw [s.m_eq,hs]
  exact (pow_mul (q^2) n J).symm

theorem realized [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {J : ℕ} (hj : 100000 ≤ J) :
    ∃ sa : ScaleParams, sa.J = J ∧ sa.c = 1 / ((J:ℝ) * log ((Q.q^2:ℕ):ℝ)) ∧
    ∃ C m v l : ℕ, l + 200 * copies Q.q ≤ v ∧
      v + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ m ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Scale Q.q sa,
      s.b = (Q.q^2)^n ∧ s.m = (Q.q^2)^(n*J) ∧
      Horizon.PriceTest Q s C (Thin.overhead Q m) T ∧
      Horizon.PriceTest Q s C (Thin.overhead Q v) T ∧
      Horizon.PriceTest Q s C (Thin.overhead Q l) T ∧
      ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  have hb : 1 ≤ log ((Q.q^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    have t := log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ Q.q by exact_mod_cast Q.prime_q.two_le)
    push_cast
    linarith only [Real.log_two_gt_d9,t]
  let sa := Sampling.params (Q.q^2) J hb hj
  obtain ⟨C,m,v,l,sm,sv,T,pos,tests⟩ := simultaneous Q hq sa
  refine ⟨sa,rfl,rfl,C,m,v,l,sm,sv,T,pos,on_powers Q.prime_q hb hj ?_⟩
  have h := PriceBridge.clash (Q:=Q) pos (tests.mono fun _ z => z.2.2)
  filter_upwards [tests,h] with s z hs
  exact ⟨z.1,z.2.1,z.2.2,hs⟩

#print axioms on_powers
#print axioms realized
end OrbArithmetic.ByPulse
