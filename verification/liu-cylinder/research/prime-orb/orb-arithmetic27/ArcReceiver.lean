import ArcSupply
import ArcInstall
import OrbRare

/-! ## Installation from separated individual points, including isolated spikes -/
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
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem point_install (Q : DigitPrime K) {s : Scale Q.q sa} (C j : ℕ) (ok : Ready Q (C+j) s) :
    let r := fineRadius (C+j) s.m ok.tall
    ∀ g : Gal(K/ℚ),
    AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g⁻¹) →
    ∀ E τ : ℝ, 0 ≤ E → 0 ≤ τ →
    Packed r s (Module.finrank ℚ K) (primeWeight g⁻¹)
      (E+reserve (number r (Module.finrank ℚ K) E τ) τ) (number r (Module.finrank ℚ K) E τ) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) → ∀ t : ℝ, 1 ≤ t →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        t (priceBound s j τ t)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  intro r g base E τ he ht hot A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow t ht'
  have hl := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let b := E / √(log s.m)
  have hb : 0 ≤ b := div_nonneg he (sqrt_nonneg _)
  have eq : b*√(log s.m) = E := div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne'
  obtain ⟨S,paid,ch,cover,cert⟩ := low Transfer.transfer Q (C := C) (k := j) ok (H.global i) adm
  let z (j : Fin n) := g • y j
  let h := height s (Module.finrank ℚ K) C
  have hh : 0 ≤ h := (height_range (Q := Q) s C).1
  have hz (j : Fin n) (l : L) : WidthLE (z j l) h :=
    (adm.height j l).map (MulSemiringAction.toRingHom _ _ g)
  have h0 : 0 ≤ height s (Module.finrank ℚ K) b := by
    change 0 ≤ (s.m:ℝ) * Q.c + b * √(log s.m)
    have := Q.c_pos
    positivity
  have hz0 (j : Fin n) (l : L) : WidthLE (z j l) (height s (Module.finrank ℚ K) b) :=
    by
      rw [height,eq]
      exact (narrow j l).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨U,D,k,keep,back,len,cost⟩ :=
    point_supply Gain.thermal hPF hd ht base (identity_density K) h0 hz0 ch (cert g) he eq hot
      (h+2*(log (nodes K h)+2*t))
  obtain ⟨T,a,b,ha,hb,hsize,hold,high,price⟩ :=
    terminal hPF V U z hh hz (nodes_one K h) ht' back (identity_density K _ _ len)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun l => (cover l).mono (fun _ _ h => hold (keep h)),high,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  unfold priceBound
  linarith only [cost,paid,price]

#print axioms point_install
end OrbArithmetic.Points
