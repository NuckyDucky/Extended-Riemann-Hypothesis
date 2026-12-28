import RatePower

/-! ## Area of the exceptional sets for the core and entire band -/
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

def thresholdArea (d : ℕ) (E τ : ℝ) := E+1+τ+log (16000*(required d E τ+1))

theorem ordinary_install (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {s : Scale Q.q sa} {C j : ℕ} (ok : Ready Q (C+j) s) (g : Gal(K/ℚ))
    {E τ F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : thresholdArea (Module.finrank ℚ K) E τ + 2*depth (C+j) s.m + 2 ≤ F)
    (high : ENNReal.ofReal (required (Module.finrank ℚ K) E τ + 2) <
      volume (highFull s g⁻¹ F))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) (t : ℝ) (ht' : 1 ≤ t) :
    Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
      t (priceBound s j τ t)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact measured Q hq (j := j) ok g he ht (debit ok.tall hd he ht)
    (full_to_core hf (required_pos hd he ht).le high) H i hPF adm narrow t ht'

theorem TestAt.tighter {C : ℕ} {E F : ℝ} {s : Scale Q.q sa} (test : TestAt Q s C E)
    (hq : 1000000 ≤ Q.q) (ok : Ready Q (C+0) s) (he : 0 ≤ E)
    (hf : thresholdArea (Module.finrank ℚ K) E 0 + 2*depth (C+0) s.m ≤ F)
    (g : Gal(K/ℚ)) :
    volume (spike s (Module.finrank ℚ K) (primeWeight g) F) <
      ENNReal.ofReal (required (Module.finrank ℚ K) E 0) := by
  obtain ⟨A,_,_,H,i,J,hPF,hred,L,_,_,ι,_,n,_,V,a,y,adm,narrow,β,f,det,expensive⟩ := test
  by_contra! high
  obtain ⟨w⟩ := measured Q hq (C := C) (j := 0) ok g⁻¹ he le_rfl
    ((debit ok.tall Module.finrank_pos he le_rfl).trans hf)
    (by rwa [inv_inv]) H i hPF adm narrow 1 le_rfl
  exact (under_ten s).not_ge (expensive.trans (w.joint hred f det))

theorem TestAt.ordinary {C : ℕ} {E F : ℝ} {s : Scale Q.q sa} (test : TestAt Q s C E)
    (hq : 1000000 ≤ Q.q) (ok : Ready Q (C+0) s) (he : 0 ≤ E)
    (hf : thresholdArea (Module.finrank ℚ K) E 0 + 2*depth (C+0) s.m + 2 ≤ F)
    (g : Gal(K/ℚ)) :
    volume (highFull s g F) ≤
      ENNReal.ofReal (required (Module.finrank ℚ K) E 0 + 2) := by
  obtain ⟨A,_,_,H,i,J,hPF,hred,L,_,_,ι,_,n,_,V,a,y,adm,narrow,β,f,det,expensive⟩ := test
  by_contra! high
  obtain ⟨w⟩ := ordinary_install Q hq (C := C) (j := 0) ok g⁻¹ he le_rfl hf
    (by rwa [inv_inv]) H i hPF adm narrow 1 le_rfl
  exact (under_ten s).not_ge (expensive.trans (w.joint hred f det))

#print axioms ordinary_install
#print axioms TestAt.tighter
#print axioms TestAt.ordinary
end OrbArithmetic.Points
