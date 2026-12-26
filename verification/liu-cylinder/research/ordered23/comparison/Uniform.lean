import Capacity
import AxisLayerDensity
import CylinderCeiling
import MultiGrid
import RecoveredView
/- Paired sextic analogue of the coverage step of openai/math
   Activation/High/Bridge.lean. See UPSTREAM-LICENSE.txt, Apache-2.0. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField
def Within (Q : DigitPrime K) {P : ScaleParams} (s : Scale Q.q P) (C : ℕ) (g : Gal(K/ℚ)) (ε : ℝ) : Prop :=
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ E : Finset ℕ, (∀ e ∈ E, 1 < e) → (∀ e ∈ E, log e ≤ 2*(s.m:ℝ)^2) →
        (E.card:ℝ) ≤ capacity s → ∃ T : Sensors (𝓞 K) L,
        (∀ j, T.Covers (lows j).x Q.q (lows j).v) ∧
        (∀ e ∈ E, ∀ j, T.CoversSmall (twin g y j) e (1 / 100) (bound (radius P))) ∧
        V.withFinal lows (twin g y) = V.withFinal lows y ∧
        T.bar V (H.global i) ≤ H.center V + charge lows + n * (1+ε)


theorem uniform (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ g : Gal(K/ℚ), g ≠ 1 ∧ g^3 = 1 ∧ derivedAverage K = primeWeight g ∧
    ∀ᶠ s in Scale.large Q.q P,
    BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) →
    Within Q s C g ε := by
  obtain ⟨g,hn,hc,ha,avail⟩ := priced Q P C
  refine ⟨g,hn,hc,ha,?_⟩
  filter_upwards [avail,tiny.eventually (gt_mem_nhds ep)] with s hs small
  intro ex A _ _ H i pf L ι _ _ _ n _ V lows y adm E he hl cap
  obtain ⟨B,initial,run⟩ := hs ex H i pf adm
  obtain ⟨T,lo,hi,same,pay⟩ := run E he
  refine ⟨T,lo,hi,same,?_⟩
  have t := (add_le_add le_rfl (total s E he hl cap) :
    startup s + _ ≤ startup s + remainder s).trans small.le
  have disc := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n)
  linarith only [pay,initial,disc]

theorem one_fits {q : ℕ} {P : ScaleParams} (s : Scale q P) :
    1 ≤ capacity s := by
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hr := (radius P).inner_pos
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_exp (by unfold stock; positivity))

#print axioms uniform
#print axioms one_fits
end Orbit23
