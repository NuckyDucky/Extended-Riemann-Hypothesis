import OrbStartPrice

/-!
## The price bound paid by one cluster

There is no span restriction in the growth or readout. The precision
of the last interpolation may be set after the configuration is fixed.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog from OrbitSchedule
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

def priceBound {q : ℕ} {P : ScaleParams} (s : Scale q P) (j : ℕ) (τ t : ℝ) :=
  1/(s.m:ℝ)^j + 1/(s.b:ℝ)^39 + 3/2*exp (-τ) + 5*exp (-t)

theorem cluster_install (Q : DigitPrime K) (sa : ScaleParams) (C j : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
    AxisGrowth.Base s (Module.finrank ℚ K) (primeWeight g⁻¹) →
    ∀ E τ W : ℝ, 0 ≤ E → 0 ≤ τ → 0 ≤ W →
    Cluster s (Module.finrank ℚ K) (primeWeight g⁻¹)
      (threshold sa (Module.finrank ℚ K) E τ W) W (need sa (Module.finrank ℚ K) E τ) →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) → ∀ t : ℝ, 1 ≤ t →
      Nonempty (Receiver Q H i V lows y g (height s (Module.finrank ℚ K) C)
        t (priceBound s j τ t)) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [FieldTarget.OrbitLow.install Transfer.transfer Q sa C j] with s low
  intro g base E τ W he ht hw hot A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow t ht'
  have hl := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let b := E / √(log s.m)
  have hb : 0 ≤ b := div_nonneg he (sqrt_nonneg _)
  have eq : b*√(log s.m) = E := div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne'
  obtain ⟨S,paid,ch,cover,cert⟩ := low (H.global i) adm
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
    strip_supply hPF hd ht base (identity_density K) h0 hz0 ch (cert g) he hw eq hot
      (h+2*(log (nodes K h)+2*t))
  obtain ⟨T,a,b,ha,hb,hsize,hold,high,price⟩ :=
    terminal hPF V U z hh hz (nodes_one K h) ht' back (identity_density K _ _ len)
  refine ⟨⟨T,a,b,ha,hb,hsize,fun l => (cover l).mono (fun _ _ h => hold (keep h)),high,hz,?_⟩⟩
  change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
  rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
  unfold priceBound
  linarith only [cost,paid,price]

lemma under_ten {q : ℕ} {P : ScaleParams} (s : Scale q P) :
    priceBound s 0 0 1 + 1/50*exp (-1) < 10 := by
  have hb : 1 ≤ (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hpow := one_le_pow₀ (n:=39) hb
  have hdiv : 1/(s.b:ℝ)^39 ≤ 1 := (div_le_one (by linarith : 0 < (s.b:ℝ)^39)).mpr hpow
  simp only [priceBound,pow_zero,div_one,neg_zero,exp_zero]
  linarith only [hdiv,exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)]

#print axioms cluster_install
#print axioms under_ten
end OrbArithmetic.Windows
