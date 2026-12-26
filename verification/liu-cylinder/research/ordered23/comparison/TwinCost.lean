import Twin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
/- Adapted from the low/high transition in openai/math Activation/Theorem.lean
   (Apache-2.0, see UPSTREAM-LICENSE.txt). Use both translated outputs at once.
   Cost at each stage is normalized by the doubled lane count. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
theorem paired (Q : DigitPrime K) (P : ScaleParams) (C : ℕ)
    (g : Gal(K/ℚ)) (hn : g ≠ 1) (hc : g^3 = 1)
    (eq : primeWeight g⁻¹ = primeWeight g) :
    ∀ᶠ s in Scale.large Q.q P,
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) L,
        S.bar V (H.global i) ≤ H.center V + charge lows + n ∧
        (∀ j, S.Covers (lows j).x Q.q (lows j).v) ∧
        Step s (primeWeight g) (both g) (height s (Module.finrank ℚ K) C)
          (fun hist => (install (shape (radius P)) (twin g y) S hist).bar V (H.global i) / (↑(n+n) : ℝ)) := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have low : LowSensors.Law := LowSensors.law Transfer.transfer
  filter_upwards [low Q P C] with s hs
  intro A _ _ H i pf L ι _ _ _ n _ V lows y adm
  obtain ⟨S,old,ch,cov,cert⟩ := hs (H.global i) adm
  change _ ≤ H.center V + _ + _ at old
  refine ⟨S,old,cov,?_⟩
  have hh : 0 ≤ height s (Module.finrank ℚ K) C := by
    change 0 ≤ s.m * Q.c + C * √(log s.m)
    have := Q.c_pos
    positivity
  have hz (j : Fin (n+n)) (l : L) :
      WidthLE (twin g y j l) (height s (Module.finrank ℚ K) C) := by
    unfold twin
    cases finSumFinEquiv.symm j with
    | inl a => exact (adm.height a l).map (MulSemiringAction.toRingHom _ _ g)
    | inr a => exact (adm.height a l).map (MulSemiringAction.toRingHom _ _ g⁻¹)
  have ch' : S.Charged V (H.global i) (↑(n+n) * budget s) := by
    obtain ⟨a,b,d,u,v,w,r,f⟩ := ch
    refine ⟨a,b,d,u,v,w,r,fun T z hz0 => (f T z hz0).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hz0
    refine sub_le_sub ?_ le_rfl
    unfold budget
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  exact Orbit23.step pf hh hz ch' (lanes g hn hc eq y cert)

#print axioms paired
end Orbit23
