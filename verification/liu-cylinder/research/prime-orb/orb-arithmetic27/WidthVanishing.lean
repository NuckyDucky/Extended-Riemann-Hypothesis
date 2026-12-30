import WidthBelow

/-! ## Arbitrarily precise receivers for a retreating width bound -/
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

variable {s : Scale Q.q sa} {C : ℕ} {A : Type} [Field A] [IsAlgClosed A]
  {H : ColdPrice A} {i : K →+* A}

def ArbitraryPrecision (Q : DigitPrime K) (s : Scale Q.q sa)
    (H : ColdPrice A) (i : K →+* A) (C : ℕ) (E T : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {L ι : Type} [Finite L] [Nonempty L] [Fintype ι]
    {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
    Admissible Q s C V a y → (∀ k l, WidthLE (y k l) (s.m*Q.c+E)) →
    ∀ g : Gal(K/ℚ), ∀ᶠ t : ℝ in atTop, ∃ h B : ℝ,
      Nonempty (Receiver Q H i V a y g h t B) ∧ B+(1/50)*exp (-t) ≤ T

theorem Reach.cheap {E u T : ℝ} {j : ℕ} (ok : Ready Q (C+j) s) (he : 0 ≤ s.m*Q.c+E)
    (start : ∀ g, Reach (Q:=Q) s g E u) (hPF : H.ProductFormulaAt i)
    (room : 1/(s.m:ℝ)^j+u < T) : ArbitraryPrecision Q s H i C E T := by
  intro n _ L ι _ _ _ V a y adm narrow g
  have small : Tendsto (fun t : ℝ => 1/(s.m:ℝ)^j+u + (5+1/50) * exp (-t))
      atTop (𝓝 (1/(s.m:ℝ)^j+u)) := by
    simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ((5:ℝ)+1/50)).const_add
      (1/(s.m:ℝ)^j+u)
  filter_upwards [eventually_ge_atTop (1:ℝ),small.eventually (Iio_mem_nhds room)] with t ht good
  refine ⟨_,_,Reach.receiver Q ok g he (start g) H i hPF adm narrow t ht,?_⟩
  change _ < T at good
  linarith only [good]

omit [IsGalois ℚ K] [IsAlgClosed A] in
theorem ArbitraryPrecision.mono {E E' T : ℝ} (h : ArbitraryPrecision Q s H i C E T)
    (he : E' ≤ E) : ArbitraryPrecision Q s H i C E' T := by
  intro n _ L ι _ _ _ V a y adm narrow
  exact h adm fun k l => (narrow k l).mono (add_le_add le_rfl he)

theorem vanishing (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) (hPF : H.ProductFormulaAt i)
    {L : Filter (Scale Q.q sa)} (late : L ≤ Scale.large Q.q sa)
    (E : Scale Q.q sa → ℝ) (down : Tendsto E L atBot) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in L, ArbitraryPrecision Q s H i C (E s) ε := by
  intro ε pos
  obtain ⟨r,hr,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (Iio_mem_nhds pos))).exists
  change exp (-r) < ε at small
  let M := 4*(Module.finrank ℚ K:ℝ)+13+r
  have m : Tendsto (fun s : Scale Q.q sa => (s.m:ℝ)) L atTop :=
    Scale.tendsto_m_real.mono_left late
  have z : Tendsto (fun s : Scale Q.q sa => 1/(s.m:ℝ)) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop m
  filter_upwards [(ready Q sa (C+1)).filter_mono late,down.eventually (eventually_le_atBot (-M)),
    (m.atTop_mul_const Q.c_pos).eventually (eventually_ge_atTop M),
    z.eventually (Iio_mem_nhds (half_pos pos))] with s ok e big narrow
  have he : 0 ≤ (s.m:ℝ)*Q.c+(-M) := by linarith only [big]
  have room : 1/(s.m:ℝ)^(1:ℕ)+exp (-r)/2 < ε := by
    rw [pow_one]
    change 1/(s.m:ℝ) < ε/2 at narrow
    linarith only [narrow,small]
  intro n _ L' ι _ _ _ V a y adm fit
  exact Reach.cheap (C:=C) (j:=1) ok he (fun g => below g hr (by unfold M;linarith)) hPF room
    adm fun k l => (fit k l).mono (add_le_add le_rfl e)

#print axioms Reach.cheap
#print axioms ArbitraryPrecision.mono
#print axioms vanishing
end OrbArithmetic.Width
