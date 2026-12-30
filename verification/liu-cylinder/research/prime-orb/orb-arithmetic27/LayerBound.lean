import LayerInstall

/-! ## Two independent upper bounds on the price exponent -/
noncomputable section
namespace OrbArithmetic.Layers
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
open OrbArithmetic.Points

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

def capacity (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {q : ℕ} (s : Scale q sa) (E F : ℝ) :=
  min (slack s (Module.finrank ℚ K) E - 1 / Module.finrank ℚ K)
    (F - E - overhead K sa)

lemma capacity_iff {q : ℕ} {s : Scale q sa} {E F τ : ℝ} :
    τ ≤ capacity K s E F ↔
      required (Module.finrank ℚ K) E τ + 1 ≤ s.H.logLength ∧
      E + τ + overhead K sa ≤ F := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast hd
  rw [capacity,le_min_iff,required_eq,slack]
  constructor
  · rintro ⟨h,b⟩
    constructor
    · field_simp at h
      linarith only [h]
    · linarith only [b]
  · rintro ⟨h,b⟩
    constructor
    · field_simp
      linarith only [h]
    · linarith only [b]

variable {q d : ℕ} {P : ScaleParams} {s : Scale q P} {E F τ : ℝ}

lemma shorter (hd : 0 < d) (he : 0 ≤ E) (h : τ ≤ slack s d E) :
    priceBound s 1 τ s.m + 1/50*exp (-(s.m:ℝ)) ≤ 9*exp (-τ) := by
  have bp : (0:ℝ) < s.b := by exact_mod_cast s.b_pos
  have mp : (0:ℝ) < s.m := by exact_mod_cast s.m_pos
  have lb : 0 ≤ log s.b := log_nonneg (by exact_mod_cast s.b_pos)
  have t := h.trans (slack_le (s := s) hd he)
  have lm : τ ≤ log s.m := by
    rw [s.m_eq,Nat.cast_pow,log_pow]
    exact t.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2 ≤ P.J by have := P.J_large;omega)) lb)
  have h1 : 1/(s.m:ℝ) ≤ exp (-τ) := by
    rw [exp_neg,← one_div (exp _)]
    exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le mp).mp lm)
  have h2 : 1/(s.b:ℝ)^39 ≤ exp (-τ) := by
    rw [exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    norm_num
    linarith only [t,lb]
  have h3 : exp (-(s.m:ℝ)) ≤ exp (-τ) :=
    exp_le_exp.mpr (neg_le_neg (lm.trans (log_le_self mp.le)))
  rw [priceBound,pow_one]
  linarith only [h1,h2,h3,exp_pos (-τ)]

theorem receiver (Q : DigitPrime K)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    (base : AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g⁻¹))
    (he : 0 ≤ E) (ht : 0 ≤ τ) (cap : τ ≤ capacity K s E F) (high : BandExcess s g F)
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) :
    ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ 9*exp (-τ) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨len,hf⟩ := capacity_iff.mp cap
  have le : τ ≤ slack s (Module.finrank ℚ K) E :=
    (le_min_iff.mp cap).1.trans (sub_le_self _ (by positivity))
  exact ⟨_,shorter hd he le,stacked_install Q C 1 ok g base E τ he ht len (high.mono hf)
    H i hPF adm narrow s.m (by exact_mod_cast s.m_pos)⟩

theorem joint (Q : DigitPrime K)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    (base : AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g⁻¹))
    (he : 0 ≤ E) (ht : 0 ≤ τ) (cap : τ ≤ capacity K s E F) (high : BandExcess s g F)
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    (J : ColdPrice (ZMod Q.q)) (hred : IsReduction (H.global i) Q.res J) {β : Type}
    (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤ 9*exp (-τ) := by
  obtain ⟨B,hb,⟨w⟩⟩ := receiver Q ok g base he ht cap high H i hPF adm narrow
  exact (w.joint hred f hf).trans hb

#print axioms capacity_iff
#print axioms shorter
#print axioms receiver
#print axioms joint
end OrbArithmetic.Layers
