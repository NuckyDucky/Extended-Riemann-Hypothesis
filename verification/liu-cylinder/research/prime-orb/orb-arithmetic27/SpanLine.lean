import SpanAllowed
import WidthLine

/-! ## A linear receiver bound with independent height

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Span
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
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

open OrbArithmetic.Width
open private ample from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final

theorem low {x : ℝ} (tr : Transfer.Theorem) (Q : DigitPrime K)
    {s : Scale Q.q sa} {C k : ℕ} (ok : Ready Q (C+k) s) :
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Allowed Q s C x V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n / (s.m : ℝ)^k ∧
        S.Charged V P (n * High.budget s) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), Tube (fineRadius (C+k) s.m ok.tall).outer s h⁻¹ V S (h • y j)) := by
  have hL := log_nonneg (show (1:ℝ) ≤ Q.q by exact_mod_cast Q.q_one_lt.le)
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  obtain ⟨r,hg,ht'⟩ := resolution hL ok.big ok.wide (one_le_pow₀ hm)
    ok.fit (exact_size (C+k) (zero_lt_one.trans_le hm))
  have hB : (s.m : ℝ) ^ C ≤ (s.m : ℝ) ^ (C+k) :=
    pow_le_pow_right₀ hm (Nat.le_add_right _ _)
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  refine ⟨r.sensors lows,OrbitLow.cost hm ht' ha.low P,
    Resolution.charged ht' (ha.low.mono le_rfl hB) P
      (ample (Nat.cast_nonneg n) hm ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,?_⟩
  change ∀ h j, Tube (exp (-(depth (C+k) s.m))^2) s h⁻¹ V _ (h • y j)
  rw [← hg]
  obtain ⟨_,adm⟩ := ha.admissible
  exact tube tr adm (r.reaches lows)
  
variable [IsGalois ℚ K]

theorem linear {s : Scale Q.q sa} {C j : ℕ} {g : Gal(K/ℚ)} {E x u w : ℝ}
    (start : Start (Q:=Q) s g E x u) (st : Stock K w) (ok : Ready Q (C+j) s)
    (he : 0 ≤ s.m * Q.c + E) :
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i →
    ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
      Allowed Q s C E V lows y → ∀ t : ℝ,
      Nonempty (Receiver Q H i V lows y g (s.m*Q.c+E)
        t (1/(s.m:ℝ)^j + u + linearBill (Module.finrank ℚ K) x w)) := by
  intro A _ _ H i hPF L ι _ _ _ n _ V lows y adm t
  have narrow := adm.height
  have hl := log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge)
  let b := E / √(log s.m)
  have eq : b*√(log s.m) = E := div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne'
  obtain ⟨S,paid,ch,cover,cert⟩ := Span.low Transfer.transfer Q (C := C) (k := j) ok (H.global i) adm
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

#print axioms low
#print axioms linear
end OrbArithmetic.Span
