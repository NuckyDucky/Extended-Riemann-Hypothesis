import WidthDemand

/-! ## Three ways to ask for a bounded price

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders OrbArithmetic.Points OrbArithmetic.Sampling
open Signed Activation Activation.Extraction
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa}
  {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
variable {C : ℕ} {e T : ℝ}
attribute [local instance] Cylinders.p277 Cylinders.p139


/-- The width budget already built into the admissibility condition. -/
def effective (s : Scale Q.q sa) (C : ℕ) (e : ℝ) := min e ((C:ℝ)*√(log s.m))

/-- One budget works for every tuple and every requested direction and precision. -/
def Budget (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice A) (i : K →+* A)
    (C : ℕ) (e T : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {E ι : Type} [Finite E] [Nonempty E] [Fintype ι]
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V a y → (∀ k l, WidthLE (y k l) (s.m*Q.c+e)) →
    ∀ g : Gal(K/ℚ), ∀ τ : ℝ, 1 ≤ τ → ∃ h B : ℝ,
      Nonempty (Receiver Q H i V a y g h τ B) ∧ B+(1/50)*exp (-τ) ≤ T

/-- A fresh choice of direction, height, precision and budget for each tuple. -/
def Flexible (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice A) (i : K →+* A)
    (C : ℕ) (e T : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {E ι : Type} [Finite E] [Nonempty E] [Fintype ι]
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V a y → (∀ k l, WidthLE (y k l) (s.m*Q.c+e)) →
    ∃ (g : Gal(K/ℚ)) (h τ B : ℝ),
      Nonempty (Receiver Q H i V a y g h τ B) ∧ B+(1/50)*exp (-τ) ≤ T

/-- A single prescribed reading at the effective width. It uses ordinary
blocks of 81 signs in characteristic 277 and retains the remainder. -/
def FirstBound (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C : ℕ) (e T : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {E ι : Type} [Finite E] [Nonempty E] [Fintype ι]
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V a y → (∀ k l, WidthLE (y k l) (s.m*Q.c+e)) →
    let x := effective (Q:=Q) s C e
    seen Q s.m (places Q x) (capacityBits Q x) G J V a y
      (first A277 A139 (Signed.pack 3 _) (fun _ _ _ => Cylinders.ordinary 3)) ≤ T

theorem Budget.flexible (h : Budget Q s H i C e T) : Flexible Q s H i C e T := by
  intro n _ E ι _ _ _ V a y adm narrow
  obtain ⟨l,B,v⟩ := h adm narrow 1 1 le_rfl
  exact ⟨1,l,1,B,v⟩

theorem Flexible.first_bound (hred : IsReduction (H.global i) Q.res J)
    (h : Flexible Q s H i C e T) : FirstBound Q s (H.restrict i) J C e T := by
  intro n _ E ι _ _ _ V a y adm narrow x
  obtain ⟨_,_,_,_,⟨r⟩,le⟩ := h adm narrow
  exact (receiver_rate hred r s (places Q x)
    (first A277 A139 (Signed.pack 3 (capacityBits Q x))
      (fun _ _ _ => Cylinders.ordinary 3))).trans le

#print axioms Budget.flexible
#print axioms Flexible.first_bound
end OrbArithmetic.Spectrum
