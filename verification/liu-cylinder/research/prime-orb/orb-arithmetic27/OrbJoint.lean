import OrbConclusion

/-!
## A whole transcript can be chosen after installation

The decision may use any earlier answers, even from different lanes.
All the answers are copied at the same final site.
-/
noncomputable section
namespace OrbArithmetic
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget.WordTrial

variable {K A L ι : Type} [Field K] [NumberField K] [Field A]
  {Q : DigitPrime K} {sa : ScaleParams} {n : ℕ} [NeZero n]
  [Finite L] [Nonempty L] [Fintype ι]
  {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}

def jointGain {β : Type} (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane L) (lows : ι → Low Q L) (n : ℕ) (f : L → β) :=
  (J.center (V.withLows lows ⊔ View.copy finalSite f) - G.center V - charge lows) / n

set_option linter.concreteInstances false in
theorem Receiver.joint [Mask.Law] [Sensors.Law] {β : Type} {g : Gal(K/ℚ)}
    {h τ B : ℝ} (w : Receiver Q H i V lows y g h τ B)
    (hred : IsReduction (H.global i) Q.res J)
    (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤ B + (1/50)*exp (-τ) := by
  have h := w.query hred y (fun _ _ _ e => e)
  refine le_trans ?_ h
  unfold jointGain answerGain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub ?_ le_rfl
  refine sub_le_sub ?_ le_rfl
  apply J.center_mono
  intro u l l' he
  exact ⟨he.1,fun hu => hf l l' fun j => congrFun (he.2 hu) j⟩

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem actual_joint [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ ε := by
  filter_upwards [actual Q hq sa C hε] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β f hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm
  exact (w.joint hred f hf).trans hb

/-- The old word bridge's exact observation, including all maps of all words. -/
theorem actual_observation [IsGalois ℚ K] [IsAlgClosed A] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V lows y →
    ∀ {X : Type} (f : (Fin n → Word s.m) → X),
      observedGain (H.restrict i) J V lows y f ≤ ε := by
  filter_upwards [actual_joint Q hq sa C hε] with s hs
  intro g hex E _ _ ι _ n _ V lows y adm X f
  exact hs g hex H i hPF adm J hred (f ∘ tuple Q s.m y)
    (fun _ _ h => congrArg f (funext fun j => congrArg (word Q s.m) (h j)))

/-- The prior target can be met by the user's lossy reading. -/
theorem actual_partial [IsGalois ℚ K] [IsAlgClosed A] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) : PartialCap Q sa (H.restrict i) J :=
  Sketch.partialBound (actual_sketch_cap hq hPF hred sa)

#print axioms Receiver.joint
#print axioms actual_joint
#print axioms actual_observation
#print axioms actual_partial
end OrbArithmetic
