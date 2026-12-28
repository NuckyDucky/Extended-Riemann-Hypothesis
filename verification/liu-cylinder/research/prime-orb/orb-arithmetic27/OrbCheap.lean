import OrbReceiver

/-! ## Arbitrarily small normalized price at the actual input -/
namespace OrbArithmetic
open Filter Real NumberField Topology
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}

/-- Only qualitative band density. There is no auxiliary-prime clause. -/
def Bands (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ g : Gal(K/ℚ), Density (Module.finrank ℚ K) (primeWeight g)

lemma small_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, 1/m + ε/3 + 5*exp (-m) + 1/50*exp (-m) ≤ ε := by
  have h : Tendsto (fun m : ℝ => 1/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have e := tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [h.eventually (ge_mem_nhds (by positivity : 0 < ε/3)),
    e.eventually (ge_mem_nhds (by positivity : 0 < ε/18))] with m hm he
  change 1/m ≤ ε/3 at hm
  change exp (-m) ≤ ε/18 at he
  linarith [exp_pos (-m)]

variable [Mask.Law] [Sensors.Law] [Gain.Law]

/-- One receiver per configuration, selected even before the compatible
residue price and before the answer partition. -/
theorem cheap (tr : Transfer.Theorem) (bands : Bands K) (Q : DigitPrime K)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ ε ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  filter_upwards [from_excess tr Q sa C 0 1 (by positivity : 0 < ε/3),
    Scale.tendsto_m_real.eventually (small_error hε)] with s hs he
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm
  have h := hs g hex (base_of_density s Module.finrank_pos (bands _)) (bands _) H i hPF adm
  simp only [zero_add,pow_one] at h
  exact ⟨_,he,h⟩

/-- The actual output may be any per-lane function of an admissible carrier. -/
theorem upper (tr : Transfer.Theorem) (bands : Bands K) (Q : DigitPrime K)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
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
  filter_upwards [cheap tr bands Q sa C hε] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β out hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm
  exact (w.query hred out hf).trans hb

#print axioms cheap
#print axioms upper
end OrbArithmetic
