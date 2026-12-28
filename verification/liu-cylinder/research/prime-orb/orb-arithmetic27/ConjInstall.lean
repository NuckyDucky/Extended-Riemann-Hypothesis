import ConjTuple
import RateAnalytic

/-! ## A receiver from a family of high directions -/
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

lemma combine {τ : ℝ} {r : ℕ} (hp : 0 < r) (n : ℕ) :
    (3/2*exp (-(τ+log r)))*(↑(r*n):ℝ) = 3/2*exp (-τ)*n := by
  have hr : (0:ℝ) < r := by exact_mod_cast hp
  rw [Nat.cast_mul,show -(τ + log r) = -τ - log r by ring,exp_sub,exp_log hr]
  field_simp

theorem install (Q : DigitPrime K) {s : Scale Q.q sa} (C j : ℕ) (ok : Ready Q (C+j) s)
    (g : Gal(K/ℚ)) {Γ : Finset (Gal(K/ℚ))} (hg : g ∈ Γ)
    {k : ℕ} (hk : 0 < k) {E τ : ℝ} (he : 0 ≤ E) (ht : 0 ≤ τ)
    (length : required (Module.finrank ℚ K) E (τ+log Γ.card) ≤ k * (s.H.logLength-1))
    (hot : ∀ u ∈ Γ, Layers.BandExcess s u (E+τ+log Γ.card+Layers.overhead K sa)) :
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      rotations Γ y k → (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) → ∀ t : ℝ, 1 ≤ t →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        t (priceBound s j τ t)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  intro A _ _ H i hPF L ι _ _ _ n _ V lows y adm rot narrow t ht'
  have hp : 0 < Γ.card := Finset.card_pos.mpr ⟨_,hg⟩
  let : NeZero (Γ.card*n) := ⟨(Nat.mul_pos hp (NeZero.pos n)).ne'⟩
  have ht0 := add_nonneg ht (log_nonneg (show (1:ℝ) ≤ Γ.card by exact_mod_cast hp))
  have hot' (u : Gal(K/ℚ)) (hu : u ∈ Γ) :
      Layers.BandExcess s u (E+(Layers.overhead K sa+(τ+log Γ.card))) :=
    (hot u hu).mono (by linarith)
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
  have hz0 (j : Fin (Γ.card*n)) (l : L) :
      WidthLE (group Γ y j l) (height s (Module.finrank ℚ K) b) := by
    rw [height,eq]
    exact (narrow (lab Γ n j).2 l).map
      (MulSemiringAction.toRingHom _ _ (lab Γ n j).1.val)
  obtain ⟨U,B,m,keep,back,len,cost⟩ :=
    supply (g := g⁻¹) hk Gain.thermal hPF hd ht0 (analytic_core s) (qualitative K)
      h0 hz0 ch (fun l => ⟨(lab Γ n l).1.val⁻¹,
        tube_eligible (fineRadius (C+j) s.m ok.tall).outer_pos
          (cert (lab Γ n l).1.val (lab Γ n l).2),
        hot' _ (lab Γ n l).1.property⟩)
      rot.available eq (spacing K sa).choose_spec.1 (spacing K sa).choose_spec.2 length
      (hot' g hg) (h+2*(log (nodes K h)+2*t))
  rw [combine hp] at cost
  obtain ⟨T,a,b,ha,hb,hsize,hold,high,price⟩ :=
    terminal hPF V U z hh hz (nodes_one K h) ht' (restrict_back hg back) (identity_density K _ _ len)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun l => (cover l).mono (fun _ _ h => hold (keep h)),high,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  unfold priceBound
  linarith only [cost,paid,price]

#print axioms combine
#print axioms install
end OrbArithmetic.Directions
