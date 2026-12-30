import WidthStraight
import WidthInstall

/-! ## One fixed additive fee for all precisions -/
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
open scoped Classical

open OrbArithmetic.Points
open Activation.Extraction Activation.LowSensors
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

def linearBill (d : ℕ) (x w : ℝ) := d*x/100 + overhead d w

theorem Start.linear {s : Scale Q.q sa} {C j : ℕ} {g : Gal(K/ℚ)} {E x u w : ℝ}
    (start : Start (Q:=Q) s g E x u) (st : Stock K w) (ok : Ready Q (C+j) s)
    (he : 0 ≤ s.m * Q.c + E) :
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Admissible Q s C V lows y →
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) → ∀ t : ℝ,
      Nonempty (Receiver Q H i V lows y g (s.m*Q.c+E)
        t (1/(s.m:ℝ)^j + u + linearBill (Module.finrank ℚ K) x w)) := by
  intro A _ _ H i hPF L ι _ _ _ n _ V lows y adm narrow t
  have hl := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let b := E / √(log s.m)
  have eq : b*√(log s.m) = E := div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne'
  obtain ⟨S,paid,ch,cover,cert⟩ := low Transfer.transfer Q (C := C) (k := j) ok (H.global i) adm
  let z (j : Fin n) := g • y j
  have h0 : 0 ≤ height s (Module.finrank ℚ K) b := by
    change 0 ≤ (s.m:ℝ) * Q.c + b * √(log s.m)
    rwa [eq]
  have hz0 (j : Fin n) (l : L) : WidthLE (z j l) (height s (Module.finrank ℚ K) b) :=
    by
      rw [height,eq]
      exact (narrow j l).map (MulSemiringAction.toRingHom _ _ g)
  have el := fun l => tube_eligible (fineRadius (C+j) s.m ok.tall).outer_pos (cert g l)
  obtain ⟨R,B,kept,old,below,hx,base⟩ := start H i hPF h0 hz0 ch el eq
  obtain ⟨W,a,b',ha,hb,size,hold,high,price⟩ :=
    straight st Gain.thermal hPF Module.finrank_pos (analytic_core s g⁻¹) (identity_density K) h0
      hz0 el kept old below eq hx (zero_lt_one.trans_le (nodes_one K (s.m*Q.c+E))) t
  refine ⟨⟨W,a,b',ha,hb,size,fun l => (cover l).mono (fun _ _ h => hold h),high,?_,?_⟩⟩
  · exact fun k l => (narrow k l).map (MulSemiringAction.toRingHom _ _ g)
  · change S.bar V (H.global i) ≤ H.center V + charge lows + n / (s.m:ℝ)^j at paid
    rw [show (n:ℝ) / (s.m:ℝ)^j = 1/(s.m:ℝ)^j*n by ring] at paid
    unfold linearBill
    linarith only [paid,base,price]

#print axioms Start.linear
end OrbArithmetic.Width
