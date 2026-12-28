import ConjInstall
import LayerBound

/-! ## Uniform finite price for the directions present in the tuple -/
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

variable {Γ : Finset (Gal(K/ℚ))} {n k : ℕ} {L : Type} {y : Fin n → L → 𝓞 K}
    {g : Gal(K/ℚ)} {E τ : ℝ}

lemma count_le (Γ : Finset (Gal(K/ℚ))) : Γ.card ≤ Module.finrank ℚ K := by
  have hc : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  exact (Finset.card_le_univ Γ).trans_eq hc

lemma rotations.count [NeZero n] (r : rotations Γ y k) : k ≤ Module.finrank ℚ K := by
  obtain ⟨Λ,h,_⟩ := r 0
  exact h ▸ count_le Λ

lemma allowance {q : ℕ} {s : Scale q sa} [NeZero n] (r : rotations Γ y k)
    (hg : g ∈ Γ) (he : 0 ≤ E) (ht : 0 ≤ τ)
    (length : required (Module.finrank ℚ K) E (τ+log Γ.card) ≤ k * (s.H.logLength-1)) :
    τ ≤ slack s 1 0 := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have ha : 0 ≤ log Γ.card := log_nonneg
    (by exact_mod_cast (Finset.card_pos.mpr ⟨_,hg⟩ : 0 < Γ.card))
  have hp : 0 ≤ s.H.logLength-1 := by
    by_contra! h
    exact (required_pos hd he (add_nonneg ht ha)).not_ge
      (length.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h.le))
  have dp : 1 ≤ (Module.finrank ℚ K:ℝ) := by exact_mod_cast hd
  rw [required_eq,mul_comm] at length
  have a := length.trans (mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ Module.finrank ℚ K by exact_mod_cast r.count) hp)
  have b := (mul_le_mul_iff_right₀ (zero_lt_one.trans_le dp)).mp a
  rw [slack,Nat.cast_one,div_one]
  linarith only [b,dp,ha,he]

theorem receiver (Q : DigitPrime K)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    {Γ : Finset (Gal(K/ℚ))} (hg : g ∈ Γ)
    {k : ℕ} (hk : 0 < k) {E τ : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (length : required (Module.finrank ℚ K) E (τ+log Γ.card) ≤ k * (s.H.logLength-1))
    (hot : ∀ u ∈ Γ, Layers.BandExcess s u (E+τ+log Γ.card+Layers.overhead K sa))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    (rot : rotations Γ y k) :
    ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ 9*exp (-τ) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have b := allowance rot hg he ht length
  exact ⟨_,shorter (by decide : 0 < 1) (le_refl (0:ℝ)) b,
    install Q C 1 ok g hg hk he ht length hot H i hPF adm rot narrow s.m
      (by exact_mod_cast s.m_pos)⟩

theorem joint (Q : DigitPrime K)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    {Γ : Finset (Gal(K/ℚ))} (hg : g ∈ Γ)
    {k : ℕ} (hk : 0 < k) {E τ : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (length : required (Module.finrank ℚ K) E (τ+log Γ.card) ≤ k * (s.H.logLength-1))
    (hot : ∀ u ∈ Γ, Layers.BandExcess s u (E+τ+log Γ.card+Layers.overhead K sa))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    (rot : rotations Γ y k)
    (J : ColdPrice (ZMod Q.q)) (hred : IsReduction (H.global i) Q.res J) {β : Type}
    (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤ 9*exp (-τ) := by
  obtain ⟨B,hb,⟨w⟩⟩ := receiver Q ok g hg hk he ht length hot H i hPF adm narrow rot
  exact (w.joint hred f hf).trans hb

#print axioms count_le
#print axioms rotations.count
#print axioms allowance
#print axioms receiver
#print axioms joint
end OrbArithmetic.Directions
