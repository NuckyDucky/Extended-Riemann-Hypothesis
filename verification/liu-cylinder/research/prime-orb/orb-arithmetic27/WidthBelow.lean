import WidthReach

/-! ## Unused width pays the remaining cost exponentially -/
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

variable {s : Scale Q.q sa} {g : Gal(K/ℚ)} {E r : ℝ}

/-- Start on the empty band. The slack below the baseline buys all the
subsequent strips by itself. There is no prime excess hypothesis. -/
theorem below (g : Gal(K/ℚ)) (hr : 0 ≤ r)
    (slack : E + (4*(Module.finrank ℚ K:ℝ)+13+r) ≤ 0) :
    Reach (Q:=Q) s g E (exp (-r)/2) := by
  intro A _ _ H i hPF L _ _ n _ V S z b hh hz _ el eq target
  have keep : Preserves S S := fun _ _ h => h
  have old : Stored S z empty 0 := ⟨1,one_pos,by simp⟩
  have len : b * √(log s.m) + (ask (Module.finrank ℚ K) 0 r/2+1) + 2 ≤
      empty.logLength / Module.finrank ℚ K := by
    rw [eq,empty_length,zero_div,ask,Nat.cast_zero]
    linarith only [slack]
  obtain ⟨W,D,j,hw,st,done,fee⟩ :=
    extend Gain.thermal hPF Module.finrank_pos hr (analytic_core s g⁻¹)
      (identity_density K) hh hz el keep old (by simp) len target
  exact ⟨W,D,j,hw,st,done,by linarith only [fee]⟩

variable {A L ι : Type} [Field A] [IsAlgClosed A]
  {C j n : ℕ} [NeZero n] [Finite L] [Nonempty L] [Fintype ι]
  {H : ColdPrice A} {i : K →+* A}
  {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}

theorem Reach.joint (ok : Ready Q (C+j) s) (he : 0 ≤ s.m * Q.c + E)
    {u : ℝ} (start : Reach (Q:=Q) s g E u) (hPF : H.ProductFormulaAt i)
    (adm : Admissible Q s C V lows y) (narrow : ∀ k l, WidthLE (y k l) (s.m*Q.c+E))
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global i) Q.res J)
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ k, y k l = y k l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤ 1/(s.m:ℝ)^j + u := by
  let B := 1/(s.m:ℝ)^j + u
  have small : Tendsto (fun t : ℝ => B + (5+1/50) * exp (-t)) atTop (𝓝 B) := by
    simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ((5:ℝ)+1/50)).const_add B
  apply ge_of_tendsto small
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  obtain ⟨w⟩ := Reach.receiver Q ok g he start H i hPF adm narrow t ht
  have claim := w.joint hred f hf
  unfold B
  linarith only [claim]

theorem below_joint (ok : Ready Q (C+j) s) (he : 0 ≤ s.m * Q.c + E)
    (hr : 0 ≤ r) (slack : E + (4*(Module.finrank ℚ K:ℝ)+13+r) ≤ 0)
    (hPF : H.ProductFormulaAt i)
    (adm : Admissible Q s C V lows y) (narrow : ∀ k l, WidthLE (y k l) (s.m*Q.c+E))
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global i) Q.res J)
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ k, y k l = y k l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤ 1/(s.m:ℝ)^j + exp (-r)/2 :=
  Reach.joint ok he (below 1 hr slack) hPF adm narrow hred f hf

#print axioms below
#print axioms Reach.joint
#print axioms below_joint
end OrbArithmetic.Width
