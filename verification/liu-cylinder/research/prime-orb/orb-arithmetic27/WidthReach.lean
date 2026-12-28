import WidthInstall

/-! ## A common final readout for any signed width allowance -/
/-! ## A receiver with a price for the width left uncovered -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows

open OrbArithmetic.Points
open Activation.Extraction Activation.LowSensors
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

def Reach (s : Scale Q.q sa) (g : Gal(K/ℚ)) (E u : ℝ) : Prop :=
  ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
  H.ProductFormulaAt i →
  ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
    {V : View Plane L} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K} {b : ℝ},
    0 ≤ height s (Module.finrank ℚ K) b →
    (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) b)) →
    S.Charged V (H.global i) (n * budget s) →
    (∀ l, Eligible s g⁻¹ V S (z l)) → b * √(log s.m) = E →
    ∀ target : ℝ, ∃ (W : Sensors (𝓞 K) L) (D : Band) (k : ℕ),
      Preserves S W ∧ Stored W z D k ∧ target < D.logLength / Module.finrank ℚ K ∧
      W.bar V (H.global i) ≤ S.bar V (H.global i) + u*n

theorem Reach.receiver (Q : DigitPrime K) {s : Scale Q.q sa} {C j : ℕ} (ok : Ready Q (C+j) s)
    (g : Gal(K/ℚ)) {E u : ℝ} (he : 0 ≤ s.m * Q.c + E)
    (start : Reach (Q := Q) s g E u) :
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) → ∀ t : ℝ, 1 ≤ t →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        t (1/(s.m:ℝ)^j + u + 5*exp (-t))) := by
  intro A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow t ht'
  have hl := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let b := E / √(log s.m)
  have eq : b*√(log s.m) = E := div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne'
  obtain ⟨S,paid,ch,cover,cert⟩ := low Transfer.transfer Q (C := C) (k := j) ok (H.global i) adm
  let z (j : Fin n) := g • y j
  let h := height s (Module.finrank ℚ K) C
  have hh : 0 ≤ h := (height_range (Q := Q) s C).1
  have hz (j : Fin n) (l : L) : WidthLE (z j l) h :=
    (adm.height j l).map (MulSemiringAction.toRingHom _ _ g)
  have h0 : 0 ≤ height s (Module.finrank ℚ K) b := by
    change 0 ≤ (s.m:ℝ) * Q.c + b * √(log s.m)
    rwa [eq]
  have hz0 (j : Fin n) (l : L) : WidthLE (z j l) (height s (Module.finrank ℚ K) b) :=
    by
      rw [height,eq]
      exact (narrow j l).map (MulSemiringAction.toRingHom _ _ g)
  have el := fun l => tube_eligible (fineRadius (C+j) s.m ok.tall).outer_pos (cert g l)
  obtain ⟨U,D,k,keep,back,len,fee⟩ := start H i hPF h0 hz0 ch el eq (h+2*(log (nodes K h)+2*t))
  obtain ⟨T,a,b,ha,hb,hsize,hold,high,price⟩ :=
    finish hPF V U z hh hz (nodes_one K h) ht' back (identity_density K _ _ len)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun l => (cover l).mono (fun _ _ h => hold (keep h)),high,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  linarith only [fee,paid,price]

#print axioms Reach.receiver
end OrbArithmetic.Width
