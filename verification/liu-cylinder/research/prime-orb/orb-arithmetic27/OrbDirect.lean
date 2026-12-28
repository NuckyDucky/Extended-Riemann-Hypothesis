import OrbMargin

/-! ## The actual excess supplies a receiver, before any question is selected -/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog eventually_log from OrbitSchedule
open private lo seed_pool from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

/-- Height-matched trigger. The original excess will imply this one. -/
def highOnBand (s : Scale Q.q sa) (g : Gal(K/ℚ)) (C : ℕ) (η : ℝ) : Prop :=
  ∀ u ∈ s.H.carrier, log Q.q / Module.finrank ℚ K + ((C+η)*√(log s.m))/s.m ≤
    s.core.weight (u/s.X) (primeWeight g⁻¹)

omit [IsGalois ℚ K] in
lemma excess_high (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g → highOnBand (Q := Q) s g C η := by
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),eventually_log (C+η)]
    with s hl hb g he u hu
  have hs : √(log s.m) ≤ log s.m := by
    have hl' : 1 ≤ log s.m := hl
    nlinarith only [hl',sq_sqrt (zero_le_one.trans hl')]
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (C:ℝ)+η)).trans hb)
    (Nat.cast_nonneg _))).trans (he u hu)

theorem near (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C : ℕ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), highOnBand (Q := Q) s g C η →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ ε ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have ht : Tendsto (fun s : Scale Q.q sa => √(log s.m)) (Scale.large Q.q sa) atTop :=
    tendsto_sqrt_atTop.comp tlog
  filter_upwards [scattered_install Q sa C 1, direct_error Q sa hη hε,
    ht.eventually (margin sa (Module.finrank ℚ K) hd C hη)]
    with s hs err hx
  intro g he A _ _ H i hPF L ι _ _ _ n _ V lows y adm
  let x := √(log s.m)
  let E : ℝ := C*x
  let τ := η/2*x
  let N := need sa (Module.finrank ℚ K) E τ
  have h0 : 0 ≤ x := sqrt_nonneg _
  have hlog : x^2 = log s.m := sq_sqrt (log_nonneg (by exact_mod_cast (show 1 ≤ s.m from (by have := s.m_ge; omega))))
  have hn : N ≤ (s.H.card:ℝ) := hx.1.trans (by rw [hlog]; exact s.regH.le_card)
  have h := hot_mono (s := s) (d := Module.finrank ℚ K)
    (wa := primeWeight g⁻¹) hx.2
  rw [full s he] at h
  have hot : Scattered s (Module.finrank ℚ K) (primeWeight g⁻¹) (E+reserve N τ) N := by
    refine ⟨mids s,by rw [mids_card]; exact hn,fun _ hz => (Finset.mem_filter.mp (h hz)).2,?_⟩
    exact (seed_pool s).apart
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast (show 1 ≤ s.m from (by have := s.m_ge; omega))
  exact ⟨_,err,hs g (signed_core Q hq s g⁻¹) E τ (by unfold E; positivity)
    (by unfold τ; positivity) hot H i hPF adm adm.height s.m hm⟩

theorem direct (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ ε ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  filter_upwards [near Q hq sa C one_pos hε,excess_high Q sa C one_pos] with s hs he g hex
  exact hs g (he g hex)

theorem direct_joint (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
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
  filter_upwards [direct Q hq sa C hε] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β f hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm
  exact (w.joint hred f hf).trans hb

#print axioms near
#print axioms direct
#print axioms direct_joint
end OrbArithmetic.Windows
