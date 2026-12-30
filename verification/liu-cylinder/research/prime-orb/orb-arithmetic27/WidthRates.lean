import WidthScale

/-! ## Three costs at the same real width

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

open OrbArithmetic.Cylinders
open OrbArithmetic.Points
open Signed Activation Activation.Extraction
attribute [local instance] readKnowledge

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
  {n slots bits C : ℕ} [NeZero n] {loss : ℝ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

def amount (Q : DigitPrime K) (x : ℝ) :=
  (Module.finrank ℚ K:ℝ)*(x-Q.C) - log Q.q - log 2

def ceilingPrice (s : Scale Q.q sa) (j : ℕ) (x : ℝ) :=
  1/(s.m:ℝ)^j + Width.cost (Module.finrank ℚ K) x + 1/2

variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

omit [Nonempty E] [NeZero n] [IsAlgClosed P] [IsAlgClosed R] [CharP P 277] [CharP R 139] in
theorem first_le_pair {d : ℕ} (e : Packing d bits) (t : Choices d bits n) :
    seen Q s.m slots bits G J V a y (first P R e t) ≤
    seen Q s.m slots bits G J V a y (totals P R e t) := by
  unfold seen jointGain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  apply J.center_mono
  intro u l l' h
  refine ⟨h.1,fun hu => ?_⟩
  have proj : ∀ w w' : Words bits n, totals P R e t w = totals P R e t w' →
      first P R e t w = first P R e t w' := by
    intro w w' hit
    unfold first
    rw [hit]
  exact proj _ _ (h.2 hu)

variable {A : Type} [Field A] [IsAlgClosed A] [IsGalois ℚ K] {H : ColdPrice A} {i : K →+* A}

def Rates (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (j : ℕ) (x loss : ℝ) {n : ℕ} (V : View Plane E) (a : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : Prop :=
  ∀ (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
    [CharP P 277] [CharP R 139]
    (e : Packing 3 (capacityBits Q x)) (t : Choices 3 (capacityBits Q x) n),
    let slots := places Q x
    let bits := capacityBits Q x
    let pre := seen Q s.m slots bits G J V a y (before P R e t)
    let both := seen Q s.m slots bits G J V a y (totals P R e t)
    let one := seen Q s.m slots bits G J V a y (first P R e t)
    pre = both ∧
    both = gain G J V a (codes (fixed bits 0 le_rfl) slots Q s.m y) ∧
    Radix.slope * amount Q x - loss < both ∧
    Radix.slope * (74/81) * amount Q x - loss < one ∧
    one ≤ both ∧ both ≤ ceilingPrice (Q := Q) s j x

theorem Full.prices {j : ℕ} {x : ℝ} (hx : Q.C ≤ x)
    (h : Full Q s (H.restrict i) J C (places Q x) (capacityBits Q x) loss n V a y)
    (ok : Ready Q (C+j) s) (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) :
    Rates Q s (H.restrict i) J j x loss V a y := by
  intro P R _ _ _ _ _ _ e t slots bits pre both one
  obtain ⟨eq,same,pair,hi,_,_⟩ := h.sample.cylinders P R ok hPF hred e t
  refine ⟨eq,same,lt_of_lt_of_le ?_ pair,lt_of_lt_of_le ?_ (h.fraction P R e t),
    first_le_pair P R (s := s) e t,hi.trans ?_⟩
  · rw [mul_assoc Radix.slope]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (lower_bits Q x) Radix.slope_pos) _
  · have hp : 0 < Radix.slope * (74/81) := mul_pos Radix.slope_pos (by norm_num)
    rw [show Radix.slope * (74/81 * capacityBits Q x) * log 2 =
        Radix.slope * (74/81) * (capacityBits Q x * log 2) by ring]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (lower_bits Q x) hp) _
  · exact add_le_add (add_le_add le_rfl
      (monotone_cost _ (overhead_pos Q _).le (places_fit hx))) le_rfl

#print axioms first_le_pair
#print axioms Full.prices
end OrbArithmetic.Spectrum
