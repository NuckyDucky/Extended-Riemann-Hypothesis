import ClassicReciprocity
import RateArea
import RateAccess

/-! ## Recover the same receiver from qualitative density for each direction

OrbitReciprocity gives the analytic continuation with no quantitative prime
estimate. The only use of that result here is in the fixed-band limit.
-/
noncomputable section
namespace OrbArithmetic.Points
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem qualitative (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (g : Gal(K/ℚ)) : Density (Module.finrank ℚ K) (primeWeight g) := by
  obtain ⟨r,hr⟩ := OrbitReciprocity.analytic K g
  exact fun B _ hc => OrbitFrob.band_lower Module.finrank_pos hr B hc

theorem analytic_core {q : ℕ} (s : Scale q sa) (g : Gal(K/ℚ)) :
    AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g) :=
  base_of_density s Module.finrank_pos (qualitative K g)

theorem analytic_area (Q : DigitPrime K)
    {s : Scale Q.q sa} {C j : ℕ} (ok : Ready Q (C+j) s) (g : Gal(K/ℚ))
    {E τ F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : E+reserve (tiles (fineRadius (C+j) s.m ok.tall) (Module.finrank ℚ K) E τ) τ ≤ F)
    (high : ENNReal.ofReal (required (Module.finrank ℚ K) E τ) ≤
      volume (spike s (Module.finrank ℚ K) (primeWeight g⁻¹) F))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) (t : ℝ) (ht' : 1 ≤ t) :
    Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
      t (priceBound s j τ t)) :=
  area_install Q C j ok g (analytic_core s g⁻¹) E τ he ht
    (high.trans (measure_mono (raise_area hf))) H i hPF adm narrow t ht'


theorem analytic_length (Q : DigitPrime K)
    {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+1) s) (g : Gal(K/ℚ))
    {E F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ slack s (Module.finrank ℚ K) E)
    (hf : demand s (Module.finrank ℚ K) (C+1) ≤ F)
    (high : ∀ u ∈ s.H.carrier, log Q.q/Module.finrank ℚ K + F/s.m ≤
        s.core.weight (u/s.X) (primeWeight g⁻¹))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) :
    ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ 9*exp (-slack s (Module.finrank ℚ K) E) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact ⟨_,bill hd he s,analytic_area Q (j := 1) ok g he ht
    ((area_debit ok.tall hd he ht).trans hf)
    (by rw [slack_exact s hd];exact band_volume high) H i hPF adm narrow s.m
    (by exact_mod_cast s.m_pos)⟩

theorem analytic_receiver (Q : DigitPrime K) (sa : ScaleParams)
    (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ B : ℝ, B + 1/50*exp (-(s.m:ℝ)) ≤ (s.m:ℝ)^(-α) ∧
        Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C) s.m B) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [ready Q sa (C+1),demand_fits Q.q sa hd (C+1),
    slack_growth Q.q sa (Module.finrank ℚ K) C cap] with s ok fits grow g high A _ _ H i
      hPF L ι _ _ _ n _ V lows y adm
  have hL : 0 ≤ log s.m := log_nonneg (by exact_mod_cast s.m_pos)
  have he : 0 ≤ C*√(log s.m) := by positivity
  have ht := le_trans (add_nonneg (mul_nonneg ha.le hL)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 9))) grow
  refine ⟨_,slack_price hd he grow,?_⟩
  exact analytic_area Q (j := 1) ok g he ht ((area_debit ok.tall hd he ht).trans fits)
    (by rw [slack_exact s hd];exact band_volume high) H i hPF adm adm.height s.m
    (by exact_mod_cast s.m_pos)

theorem analytic_joint (Q : DigitPrime K)
    (sa : ScaleParams) (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
      ∀ {β : Type} (f : L → β),
        (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
        jointGain (H.restrict i) J V lows n f ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [analytic_receiver Q sa C ha cap] with s hs
  intro g hex A _ _ H i hPF L ι _ _ _ n _ V lows y adm J hred β f hf
  obtain ⟨B,hb,⟨w⟩⟩ := hs g hex H i hPF adm
  exact (w.joint hred f hf).trans hb
#print axioms qualitative
#print axioms analytic_core
#print axioms analytic_area
#print axioms analytic_length
#print axioms analytic_receiver
#print axioms analytic_joint
end OrbArithmetic.Points

namespace OrbArithmetic.Cylinders
open Filter NumberField Real FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction DigitSum FieldTarget.WordTrial Signed
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}
open Points

theorem analytic_cheap [IsGalois ℚ K]
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V lows y →
    ∀ {X : Type} (f : (Fin n → Word s.m) → X),
      observedGain (H.restrict i) J V lows y f ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [analytic_joint Q sa C ha cap] with s hs
  intro g hex E _ _ ι _ n _ V lows y adm X f
  exact hs g hex H i hPF adm J hred (f ∘ tuple Q s.m y)
    (fun _ _ h => congrArg f (funext fun j => congrArg (word Q s.m) (h j)))

theorem analytic_paid [IsGalois ℚ K]
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {α : ℝ} (ha : 0 < α) (cap : α < sa.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V a y →
    ∀ (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
      [CharP P 277] [CharP R 139] (d : ℕ) (e : Packing d (extra s.m))
      (t : Choices d (extra s.m) n),
    let G := H.restrict i
    observedGain (m := s.m) G J V a y (before P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (before P R e t) ≤ (s.m:ℝ)^(-α) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) ≤ (s.m:ℝ)^(-α) ∧
    observedGain (m := s.m) G J V a y (first P R e t) ≤ (s.m:ℝ)^(-α) := by
  filter_upwards [analytic_cheap hPF hred sa C ha cap] with s hs
  intro g hex E _ _ ι _ n _ V a y adm P R _ _ _ _ _ _ d e t
  exact ⟨unchanged (access P R e t),unchanged (injective P R e t),
    hs g hex adm _,hs g hex adm _,hs g hex adm _⟩

#print axioms analytic_cheap
#print axioms analytic_paid
end OrbArithmetic.Cylinders
