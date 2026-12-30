import ArcFull

/-! ## Installation from scattered individual large values of the full prime sum -/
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
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ}

omit [IsGalois ℚ K] in
lemma full_to_core {s : Scale q sa} {g : Gal(K/ℚ)} {F G W : ℝ} (h : F+2 ≤ G)
    (hw : 0 ≤ W)
    (big : ENNReal.ofReal (W+2) < volume (highFull s g G)) :
    ENNReal.ofReal W ≤ volume (spike s (Module.finrank ℚ K) (primeWeight g) F) := by
  by_contra! small
  apply big.not_ge
  rw [ENNReal.ofReal_add hw (by norm_num)]
  exact (measure_mono (compare h)).trans ((measure_union_le ..).trans
    (add_le_add small.le (long_gap s _ (primeWeight_le g))))

theorem full_install (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {s : Scale Q.q sa} {C j : ℕ} (ok : Ready Q (C+j) s) (g : Gal(K/ℚ))
    {E τ F : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : offset (Module.finrank ℚ K) E τ + 2*depth (C+j) s.m + 2 ≤ F)
    (high : ENNReal.ofReal (4*lengthNeeded (Module.finrank ℚ K) E τ + 2) <
      volume (highFull s g⁻¹ F))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E)) (t : ℝ) (ht' : 1 ≤ t) :
    Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
      t (priceBound s j τ t)) := by
  have hk := lengthNeeded_pos (d := Module.finrank ℚ K) Module.finrank_pos he ht
  exact mass_install Q hq (j := j) ok g he ht le_rfl
    (full_to_core hf (by positivity) high) H i hPF adm narrow t ht'

#print axioms full_install
end OrbArithmetic.Points
