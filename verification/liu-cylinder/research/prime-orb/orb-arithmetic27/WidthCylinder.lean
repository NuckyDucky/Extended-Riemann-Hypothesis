import WidthPrice

/-! ## The full signed experiment on exactly the same source

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Radix
open OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders
open OrbArithmetic.Points
open Signed Activation Activation.Extraction
attribute [local instance] readKnowledge

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
  {n slots bits C : ℕ} [NeZero n] {loss : ℝ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

def retained (d r : ℕ) := (r:ℝ) - missed d r

lemma remaining (d r : ℕ) : (2/3:ℝ)*r ≤ retained d r := by
  unfold retained
  have h : 3*(missed d r:ℝ) ≤ r := by exact_mod_cast (Nat.le.intro (lost d r))
  linarith

variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139] {d : ℕ}

theorem Sample.first_bound (h : Sample Q s G J C slots bits loss n V a y)
    (e : Packing d bits) (t : Choices d bits n) :
    slope * retained d bits * log 2 - loss ≤
      seen Q s.m slots bits G J V a y (first P R e t) := by
  have hm : missed d bits ≤ bits := by have h := lost d bits; omega
  exact h.floor _ _ hm (first_fiber P R e t)

variable {A : Type} [Field A] [IsAlgClosed A] [IsGalois ℚ K] {H : ColdPrice A} {i : K →+* A}

theorem Sample.cylinders (h : Sample Q s (H.restrict i) J C slots bits loss n V a y)
    {j : ℕ} (ok : Points.Ready Q (C+j) s) (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) (e : Packing d bits) (t : Choices d bits n) :
    let G := H.restrict i
    let B := 1/(s.m:ℝ)^j + Width.cost (Module.finrank ℚ K) (overhead Q slots) + 1/2
    let pre := seen Q s.m slots bits G J V a y (before P R e t)
    let pair := seen Q s.m slots bits G J V a y (totals P R e t)
    let one := seen Q s.m slots bits G J V a y (first P R e t)
    pre = pair ∧ pair = gain G J V a (codes (fixed bits 0 le_rfl) slots Q s.m y) ∧
    slope * bits * log 2 - loss ≤ pair ∧ pair ≤ B ∧
    slope * retained d bits * log 2 - loss ≤ one ∧ one ≤ B := by
  intro G B pre pair one
  have eq : pair = gain G J V a (codes (fixed bits 0 le_rfl) slots Q s.m y) :=
    seen_eq _ (injective P R e t)
  refine ⟨?_,eq,h.full _ (injective P R e t),h.upper ok hPF hred _,
    h.first_bound P R e t,h.upper ok hPF hred _⟩
  exact (seen_eq _ (access P R e t)).trans eq.symm

#print axioms remaining
#print axioms Sample.first_bound
#print axioms Sample.cylinders
end OrbArithmetic.Radix
