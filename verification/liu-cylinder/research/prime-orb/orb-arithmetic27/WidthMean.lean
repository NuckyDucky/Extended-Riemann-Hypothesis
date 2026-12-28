import WidthSpectrum

/-! ## A uniform-input lower bound from the exact sum

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

private lemma tangent {I : Type} [Fintype I] (n : I → ℝ) (hn : ∀ i, 0 < n i)
    {w b t N L : ℝ} (hb : 0 < b) (hN : 0 < N)
    (mass : ∑ i, n i = N) (mean : ∑ i, n i * log (n i) = N * L)
    (price : exp (b⁻¹ * t) = ∑ i, exp (b⁻¹ * (w * log (n i)))) :
    b * log N - (b-w) * L ≤ t := by
  let k := b⁻¹ * (b-w)
  have h : N ≤ exp (k * L + b⁻¹ * t) := by
    rw [exp_add,price,Finset.mul_sum]
    calc
      N = ∑ i, (n i + (k*L) * n i - k * (n i * log (n i))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, mass, mean]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ = n i * (k * (L - log (n i)) + 1) := by ring
          _ ≤ n i * exp (k * (L - log (n i))) :=
            mul_le_mul_of_nonneg_left (add_one_le_exp _) (hn i).le
          _ = _ := by
            conv => lhs; lhs; rw [← exp_log (hn i)]
            rw [← exp_add,← exp_add]
            congr 1
            unfold k
            field_simp
            ring
  have t' := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hN).mpr h) hb.le
  unfold k at t'
  field_simp at t'
  linarith only [t']

variable {K Y X : Type} [Field K] [Finite Y] [Nonempty Y] [Fintype X]
  {v : AbsoluteValue K ℝ} (J : PlanePrice v) (a : Finset Plane)

theorem mean_price (hb : 0 < wide a) (f : Y → X) (onto : Function.Surjective f)
    {N L : ℝ} (hN : 0 < N)
    (mass : ∑ i, (Nat.card (Piece f i):ℝ) = N)
    (mean : ∑ i, (Nat.card (Piece f i):ℝ) * log (Nat.card (Piece f i)) = N * L) :
    wide a * log N - (wide a - width a) * L ≤ J.center (board a f) := by
  have hn : ∀ i, 0 < (Nat.card (Piece f i):ℝ) := by
    intro i
    have : Nonempty (Piece f i) := by obtain ⟨y,h⟩ := onto i; exact ⟨y,h⟩
    exact_mod_cast Nat.card_pos
  apply tangent _ hn hb hN mass mean
  have h := expBot_soft hb.ne'
    (fun i => (↑(width a * log (Nat.card (Piece f i))) : WithBot ℝ))
  rw [← spectrum J a f onto] at h
  exact h

#print axioms mean_price
end OrbArithmetic.Spectrum
