import Payback
/- Adapted from OpenAI math Activation/Theorem.lean, withFinal_conj,
   Apache-2.0. The two copies preserve the original equivalence of labels. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] {n : ℕ}

theorem recover (g : Gal(K/ℚ)) (y : Fin n → L → 𝓞 K) (e f : L) :
    (∀ j, twin g y j e = twin g y j f) ↔ (∀ k, y k e = y k f) := by
  constructor
  · intro h k
    have he := h ((@finSumFinEquiv n n) (.inl k))
    simp only [twin,Equiv.symm_apply_apply,Sum.elim_inl,Pi.smul_apply] at he
    exact (MulAction.injective g) he
  · intro h j
    unfold twin
    cases finSumFinEquiv.symm j <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,h]

theorem same_final {Q : DigitPrime K} {ι : Type} [Finite ι]
    (V : View Plane L) (lows : ι → Low Q L) (g : Gal(K/ℚ)) (y : Fin n → L → 𝓞 K) :
    V.withFinal lows (twin g y) = V.withFinal lows y := by
  ext s e f
  simp only [View.withFinal,View.rel_sup,View.rel_copy,funext_iff,recover]

theorem half_gain {Q : DigitPrime K} {ι : Type} [Fintype ι] [Finite L]
    (V : View Plane L) (lows : ι → Low Q L) (g : Gal(K/ℚ)) (y : Fin n → L → 𝓞 K)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    2 * gain H J V lows (twin g y) = gain H J V lows y := by
  rw [gain,gain,same_final,Nat.cast_add,← two_mul,← mul_div_assoc,mul_div_mul_left _ _ two_ne_zero]

#print axioms recover
#print axioms same_final
#print axioms half_gain
end Orbit23
