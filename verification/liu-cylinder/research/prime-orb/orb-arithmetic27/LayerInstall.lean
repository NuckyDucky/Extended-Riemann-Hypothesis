import LayerSupply
import RatePower

/-! ## A fixed cost for the full band at every admissible scale -/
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem spacing (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (sa : ScaleParams) :
    ∃ D : ℕ, 2 ≤ D ∧ Supports sa.c (Module.finrank ℚ K)
      (primeWeight (1 : Gal(K/ℚ))) D :=
  supports sa.c_pos Module.finrank_pos (identity_density K) (primeWeight_nonneg _)

def overhead (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (sa : ScaleParams) :=
  toll sa.c (Module.finrank ℚ K) (spacing K sa).choose

lemma overhead_one (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (sa : ScaleParams) :
    1 ≤ overhead K sa := toll_one sa.c_pos _ _

def BandExcess {q : ℕ} (s : Scale q sa) (g : Gal(K/ℚ)) (F : ℝ) : Prop :=
  ∀ u ∈ s.H.carrier, log q/Module.finrank ℚ K + F/s.m ≤
    s.core.weight (u/s.X) (primeWeight g⁻¹)

omit [IsGalois ℚ K] in
lemma BandExcess.mono {q : ℕ} {s : Scale q sa} {g : Gal(K/ℚ)} {x y : ℝ}
    (h : BandExcess s g y) (le : x ≤ y) : BandExcess s g x :=
  fun u hu => (add_le_add le_rfl (div_le_div_of_nonneg_right le
    (Nat.cast_nonneg _))).trans (h u hu)

theorem stacked_install (Q : DigitPrime K) {s : Scale Q.q sa} (C j : ℕ) (ok : Ready Q (C+j) s) :
    ∀ g : Gal(K/ℚ),
    AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g⁻¹) →
    ∀ E τ : ℝ, 0 ≤ E → 0 ≤ τ →
    required (Module.finrank ℚ K) E τ + 1 ≤ s.H.logLength →
    BandExcess s g (E + τ + overhead K sa) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) → ∀ t : ℝ, 1 ≤ t →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        t (priceBound s j τ t)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  intro g base E τ he ht length hot A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow t ht'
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
  obtain ⟨U,B,k,keep,back,len,cost⟩ :=
    supply Gain.thermal hPF hd ht base (identity_density K) h0 hz0 ch
      (fun l => tube_eligible (fineRadius (C+j) s.m ok.tall).outer_pos (cert g l)) eq
      (spacing K sa).choose_spec.1 (spacing K sa).choose_spec.2 length
      (hot.mono (by unfold overhead;linarith))
      (h+2*(log (nodes K h)+2*t))
  obtain ⟨T,a,b,ha,hb,hsize,hold,high,price⟩ :=
    terminal hPF V U z hh hz (nodes_one K h) ht' back (identity_density K _ _ len)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun l => (cover l).mono (fun _ _ h => hold (keep h)),high,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  unfold priceBound
  linarith only [cost,paid,price]

#print axioms spacing
#print axioms overhead_one
#print axioms BandExcess.mono
#print axioms stacked_install
end OrbArithmetic.Layers
