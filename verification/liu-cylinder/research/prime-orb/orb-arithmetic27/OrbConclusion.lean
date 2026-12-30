import OrbInput
import OrbRecovery

/-!
## The arithmetic receiver with historical inputs instantiated

The only number theoretic conditions in the fixed-Q conclusion are those
on the field and the digit prime. We first recover the core estimate by
testing a recurrence on a different scale. We then use that estimate to
turn the given single-scale excess into the requested receiver.
-/
namespace OrbArithmetic
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget.WordTrial
open FieldTarget.AxisGrowth (Base)

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

/-- No hypothesis about the ambient field's individual nonidentity distributions.
The obstruction is obtained from one family of expensive Orb observations. -/
theorem block (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ),
      ¬ Supply (Q := Q) s g C 0 1 := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact supply_blocked Transfer.transfer (identity_density K) hPF hred (circuits Q hq P _ J)

/-- Recover the required lower bound for every given regular core. -/
theorem core (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (s : Scale Q.q sa)
    (g : Gal(K/ℚ)) : Base s (Module.finrank ℚ K) (primeWeight g) :=
  base_from_sketch Q (block Q hq) s g

/-- Actual single-scale excess pays for an answer-independent receiver.
The threshold does not depend on the direction, prices, or carrier. -/
theorem actual (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ ε ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  filter_upwards [from_excess Transfer.transfer Q sa C 0 1 (by positivity : 0 < ε/3),
    Scale.tendsto_m_real.eventually (small_error hε)] with s hs he
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm
  have h := hs g hex (core Q hq s g⁻¹) (identity_density K) H i hPF adm
  simp only [zero_add,pow_one] at h
  exact ⟨_,he,h⟩

/-- The final normalized bound includes the price of the low residues. -/
theorem actual_upper (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (out : Fin n → L → β),
      (∀ j l l', y j l = y j l' → out j l = out j l') →
      answerGain (H.restrict i) J V lows out ≤ ε := by
  filter_upwards [actual Q hq sa C hε] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β out hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm
  exact (w.query hred out hf).trans hb

variable {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A}
  {i : K →+* A} {J : ColdPrice (ZMod Q.q)}

theorem actual_sketch_upper (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V lows y → ∀ D : Sketch.Reader,
    observedGain (H.restrict i) J V lows y (Sketch.sketch (m := s.m) D) ≤ ε := by
  filter_upwards [actual_upper Q hq sa C hε] with s hu
  intro g exc E _ _ ι _ n _ V lows y adm D
  exact hu g exc H i hPF adm J hred (fun j e => Sketch.sketch D (tuple Q s.m y e) j)
    (sketch_factors Q y D)

/-- The precise receiver type in the prior Prime Orb bridge. -/
theorem actual_sketch_cap (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) : Sketch.Cap Q sa (H.restrict i) J := by
  obtain ⟨D⟩ := Sketch.existsReader
  intro C
  refine ⟨1,?_⟩
  filter_upwards [actual_sketch_upper hq hPF hred sa C one_pos] with s hs
  intro g exc E _ _ ι _ n _ V lows y adm _
  exact ⟨D,hs g exc adm D⟩

/-- Same fixed digit prime, all directions, no input price or circuit assumptions. -/
theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact Sketch.no_excess_of_sketch (circuits Q hq sa _ J)
    (actual_sketch_cap hq hPF hred sa)

/-- Choose the digit prime before all scale parameters. -/
theorem no_excess_for_field (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ Q : DigitPrime K, 1000000 ≤ Q.q ∧
      ∀ sa : ScaleParams, ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  exact ⟨Q,hq.le,no_excess Q hq.le⟩

#print axioms block
#print axioms core
#print axioms actual
#print axioms actual_upper
#print axioms actual_sketch_upper
#print axioms actual_sketch_cap
#print axioms no_excess
#print axioms no_excess_for_field
end OrbArithmetic
