import ConjPower

/-! ## The full exponent for Galois stable tuples -/
noncomputable section
namespace OrbArithmetic.Directions
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

def Stable {n : ℕ} {L : Type} (y : Fin n → L → 𝓞 K) : Prop :=
  ∀ j, ∀ a : Gal(K/ℚ), ∃ i, a • y j = y i

lemma Stable.all {n : ℕ} {L : Type} {y : Fin n → L → 𝓞 K} (h : Stable y)
    (g : Gal(K/ℚ)) : rotations (orbit g) y (Module.finrank ℚ K) := by
  intro j
  refine ⟨Finset.univ,?_,?_⟩
  · rw [Finset.card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  intro a _
  obtain ⟨i,hi⟩ := h j (g⁻¹ * a)
  refine ⟨g,self_mem g,i,?_⟩
  rw [← hi]
  funext u
  apply Subtype.ext
  change a _ = g (g.symm (a _))
  rw [AlgEquiv.apply_symm_apply]

omit [IsGalois ℚ K] in
lemma integers {n : ℕ} {L : Type} {y : Fin n → L → 𝓞 K}
    (h : ∀ j l, ∃ z : ℤ, y j l = z) : Stable y := by
  intro j a
  refine ⟨j,?_⟩
  funext l
  change a • y j l = y j l
  obtain ⟨z,hz⟩ := h j l
  rw [hz]
  exact map_intCast (MulSemiringAction.toRingHom _ _ a) z

theorem full (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) {α : ℝ}
    (ha : 0 < α) (cap : α < sa.c^2) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y → Stable y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ (s.m:ℝ)^(-α) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have bound : α < (Module.finrank ℚ K:ℝ)*sa.c^2/Module.finrank ℚ K := by
    rw [mul_div_cancel_left₀ _ (by positivity : (Module.finrank ℚ K:ℝ) ≠ 0)]
    exact cap
  filter_upwards [powered_joint Q sa C hd ha bound] with s hs g hex A _ _ H i hPF L ι
      _ _ _ n _ V lows y adm stable
  exact hs g hex H i hPF adm (stable.all g)

#print axioms Stable.all
#print axioms integers
#print axioms full
end OrbArithmetic.Directions
